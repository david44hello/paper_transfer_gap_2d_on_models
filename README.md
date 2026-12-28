# One Spin Component Detects the Full Transfer Gap in the Square-Lattice O(N) Model for N ≥ 3

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/NGXKM.SZPNB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25684615  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25684614

## Abstract

For the classical nearest-neighbor bilinear O(N) ferromagnet of unit spins on the square lattice at zero field, in its periodic plane state, we prove that for every N ≥ 3 and every positive finite temperature the full transfer gap equals the axial spin mass (the inverse axial exponential spin correlation length). The spectral gap above the constants in the SO(N)-invariant sector lies between this mass and twice this mass; these bounds apply to the invariant sector as a whole, without asserting that any single observable attains either endpoint. Combined with our earlier charged-sector asymptotics for N ≥ 4, this establishes Polyakov's one-loop mass-gap law with exponent 2π/(N-2) for both the full transfer gap and the rotation-invariant sector for every N ≥ 4, supplying the missing lower bound on the rotation-invariant gap when N ≥ 5. As the main finite-volume ingredient, on every finite undirected graph of zero-field ferromagnetic unit spins with N ≥ 2, we bound the magnitude of the covariance of any two nonempty spin monomials by 64^n n! times the largest magnitude of the single-component spin two-point function between their supports, where n is the total degree. The proof combines the polynomial Lee–Yang theorem for classical rotors with a weighted sign-averaging comparison for real stable polynomials.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_transfer_gap_2d_on_models/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of Theorem 1.1 (fixed `β` and equation (1.1) one-loop law), Remark 1.2, Theorem 2.1, and Lemma 2.2 of version 1 (`5` compared declarations in `lean/RegistryChallenge.lean`, each conditional on explicit typed published hypotheses, plus `3` unconditional supporting constructions for periodic limits and reflection realizations, `8` declarations total) — checked against their stated Lean declarations via `lake comparator` and independently verified with `nanoda 0.4.32`. The cited literature results (D'Ambrosio Theorem 5.1, Barez Gibbs identification/uniqueness for `N = 3`, reference 9 Theorem 1.1 for `N = 3` axial decay, Goel Theorem 1.1 for `N ≥ 4`, and reference 8 Proposition 2.3 for Remark 1.2) enter as explicit typed hypotheses and are not proved here. The proofs use only Lean's standard axioms, with no custom axioms, paper-specific proof steps, or computer-check hypotheses assumed.

The [Lean README](lean/README.md) details the compared statements, assumptions, and verification commands. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_transfer_gap_2d_on_models/

## Contents

- `paper/transfer_gap_2d_on_models_v1.pdf`: the paper (v1, 7 pages).
- `paper/transfer_gap_2d_on_models_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: rights notice for the Lean files and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files, verification scripts, and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE`). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_transfer_gap_2d_on_models/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_transfer_gap_2d_on_models/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 11:30:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)
- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_transfer_gap_2d_on_models/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_transfer_gap_2d_on_models/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (106 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 02:20:12 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 02:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
