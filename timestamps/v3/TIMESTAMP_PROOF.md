# Cryptographic Timestamp Proof — paper_clonal-lineage-tracing-breaks-cell-death-barrier (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_clonal-lineage-tracing-breaks-cell-death-barrier (v3)`
- **Proof Package Generated:** `2026-12-23 14:36:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `65cdeb453fc18e2d342437c42afa6a740576e041988cdc1b205d2e763ba93372`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:36:02 UTC** (signed by DigiCert, serial `0x8A17B879B99587D1380655A9A6E33860`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `clonal_lineage_tracing_cell_death_barrier_v3.pdf` | 1,055,636 | `39a1abf0b068e85ac5682812ff46777b49851bda0fca7e73573b44894df965d0` |
| `clonal_lineage_tracing_cell_death_barrier_v3.tex` | 126,575 | `6d35984726cdd4ff9ee08a489208aab28a528d7c75e7ace558248d7ef1c7255a` |
| `clonal_lineage_tracing_cell_death_barrier_v3_source.zip` | 510,134 | `e5464be5dcd5a37eeaf1f40cc913caecb18344130650fb738fa7914911dcf22b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `65cdeb453fc18e2d342437c42afa6a740576e041988cdc1b205d2e763ba93372`) at **`2026-12-23 14:36:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `clonal_lineage_tracing_cell_death_barrier_v3.pdf.tsr` certifies `clonal_lineage_tracing_cell_death_barrier_v3.pdf` (SHA-256 `39a1abf0b068e85ac5682812ff46777b49851bda0fca7e73573b44894df965d0`) at **`2026-12-23 14:36:02 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `65cdeb453fc18e2d342437c42afa6a740576e041988cdc1b205d2e763ba93372`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `clonal_lineage_tracing_cell_death_barrier_v3.pdf.ots` certifies `clonal_lineage_tracing_cell_death_barrier_v3.pdf` (SHA-256 `39a1abf0b068e85ac5682812ff46777b49851bda0fca7e73573b44894df965d0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568340
- **GitHub:** https://github.com/david44hello/paper_clonal-lineage-tracing-breaks-cell-death-barrier/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568340`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_clonal-lineage-tracing-breaks-cell-death-barrier/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_clonal-lineage-tracing-breaks-cell-death-barrier`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `clonal_lineage_tracing_cell_death_barrier_v3.pdf` and `clonal_lineage_tracing_cell_death_barrier_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
