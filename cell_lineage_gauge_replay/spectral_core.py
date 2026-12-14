#!/usr/bin/env python3
"""
Shared exact odd-grid Fourier spectral operators on S^1 and T^2.
Odd grid sizes eliminate the alternating Nyquist null mode of real Fourier D1.
"""
import numpy as np
from scipy.linalg import expm


def fourier_ops_1d(N):
    """Exact spectral grid and differentiation matrices D1, D2 on [0, 2*pi) for odd N."""
    if N % 2 != 1:
        raise ValueError(f"Odd grid size required to avoid Nyquist null mode; got N={N}")
    x = np.linspace(0.0, 2.0 * np.pi, N, endpoint=False)
    dx = 2.0 * np.pi / N
    k = np.fft.fftfreq(N, d=1.0 / N)
    F = np.fft.fft(np.eye(N), axis=0)
    Finv = np.fft.ifft(np.eye(N), axis=0)
    D1 = (Finv @ (np.diag(1j * k) @ F)).real
    D2 = (Finv @ (np.diag(-(k ** 2)) @ F)).real
    return x, dx, D1, D2


def fourier_ops_2d(Nx, Ny=None):
    """Exact tensor-product spectral grid and derivative matrices on T^2 = [0, 2*pi)^2 for odd Nx, Ny."""
    if Ny is None:
        Ny = Nx
    x1, dx, D1x_1d, D2x_1d = fourier_ops_1d(Nx)
    y1, dy, D1y_1d, D2y_1d = fourier_ops_1d(Ny)
    X, Y = np.meshgrid(x1, y1, indexing="ij")
    Ix = np.eye(Nx)
    Iy = np.eye(Ny)
    Dx = np.kron(D1x_1d, Iy)
    Dy = np.kron(Ix, D1y_1d)
    Dxx = np.kron(D2x_1d, Iy)
    Dyy = np.kron(Ix, D2y_1d)
    Dxy = np.kron(D1x_1d, D1y_1d)
    return X.ravel(), Y.ravel(), dx * dy, Dx, Dy, Dxx, Dyy, Dxy


def generator_1d(b, D, r, D1, D2):
    """Backward generator (L + r) f = b f' + (1/2) D f'' + r f."""
    return np.diag(b) @ D1 + 0.5 * np.diag(D) @ D2 + np.diag(r)


def generator_2d(bx, by, Dxx_f, Dxy_f, Dyy_f, r, Dx, Dy, Dxx, Dyy, Dxy):
    """Backward generator (L + r) f = b.grad f + (1/2) D : Hess f + r f on T^2."""
    return (
        np.diag(bx) @ Dx
        + np.diag(by) @ Dy
        + 0.5 * np.diag(Dxx_f) @ Dxx
        + np.diag(Dxy_f) @ Dxy
        + 0.5 * np.diag(Dyy_f) @ Dyy
        + np.diag(r)
    )


def propagate_rk4(gen_fn, N, t_start, t_end, n_steps):
    """
    Propagate K_{t_start, t_end} satisfying d/dt K_{s,t} = K_{s,t} A(t) via classical RK4.
    Acts on functions on the right (K f) and on row densities on the left (u_t = u_s K_{s,t}).
    """
    if abs(t_end - t_start) < 1e-15:
        return np.eye(N)
    dt = (t_end - t_start) / n_steps
    K = np.eye(N)
    t = t_start
    for _ in range(n_steps):
        A1 = gen_fn(t)
        A2 = gen_fn(t + 0.5 * dt)
        A4 = gen_fn(t + dt)
        k1 = K @ A1
        k2 = (K + 0.5 * dt * k1) @ A2
        k3 = (K + 0.5 * dt * k2) @ A2
        k4 = (K + dt * k3) @ A4
        K = K + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        t += dt
    return K


def solve_fkpp_backward_1d(w_terminal, fields_fn, D1, D2, t_start, t_end, n_steps):
    """
    Solve backward FKPP equation -dw/dt = L_t w + (beta_t - delta_t) w - beta_t w^2
    from t_end down to t_start via RK4.
    """
    dt = (t_end - t_start) / n_steps
    w = w_terminal.copy()
    t = t_end
    for _ in range(n_steps):
        def rhs(tau, u):
            b, D, beta, delta, _ = fields_fn(tau)
            return b * (D1 @ u) + 0.5 * D * (D2 @ u) + (beta - delta) * u - beta * (u ** 2)
        k1 = rhs(t, w)
        k2 = rhs(t - 0.5 * dt, w + 0.5 * dt * k1)
        k3 = rhs(t - 0.5 * dt, w + 0.5 * dt * k2)
        k4 = rhs(t - dt, w + dt * k3)
        w = w + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        t -= dt
    return w
