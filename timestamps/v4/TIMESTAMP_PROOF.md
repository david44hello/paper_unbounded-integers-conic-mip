# Cryptographic Timestamp Proof — paper_unbounded-integers-conic-mip (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_unbounded-integers-conic-mip (v4)`
- **Proof Package Generated:** `2026-12-23 04:35:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a8849438de7d4e0bab20d71ad9f1a6950f31756483e36f8f59bb0f2268e38361`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:35:11 UTC** (signed by DigiCert, serial `0xDF7367366616D85F966D1B2EAFA439EC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf` | 630,179 | `1309cd24702591de081b96bbd691dcd16aff122457f92e3130abde5e5f3a29b2` |
| `Goel_Unbounded_Integers_Conic_MIP_v4.tex` | 46,812 | `b4af51756eb1950537022be589429e48e50e7d98751a36534a06183a916bdd57` |
| `Goel_Unbounded_Integers_Conic_MIP_v4_source.zip` | 21,450 | `d65f85c63e3952f1e173bf50373038530c4fad26ad93cb1b73ba803d320483a5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a8849438de7d4e0bab20d71ad9f1a6950f31756483e36f8f59bb0f2268e38361`) at **`2026-12-23 04:35:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf.tsr` certifies `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf` (SHA-256 `1309cd24702591de081b96bbd691dcd16aff122457f92e3130abde5e5f3a29b2`) at **`2026-12-23 04:35:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a8849438de7d4e0bab20d71ad9f1a6950f31756483e36f8f59bb0f2268e38361`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf.ots` certifies `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf` (SHA-256 `1309cd24702591de081b96bbd691dcd16aff122457f92e3130abde5e5f3a29b2`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551808
- **GitHub:** https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551808`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_unbounded-integers-conic-mip`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_unbounded-integers-conic-mip (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf` and `Goel_Unbounded_Integers_Conic_MIP_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
