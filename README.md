# zfc-forcing-lean

- **Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID: [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))
- **Release:** `v1.1.0` · **Zenodo Concept DOI:** [`10.5281/zenodo.24947273`](https://doi.org/10.5281/zenodo.24947273) (v1.0.0 archival DOI: [`10.5281/zenodo.24947274`](https://doi.org/10.5281/zenodo.24947274))
- **Companion Technical Preprint:** [`aiXiv:2612.02563`](https://aixiv.online/abs/2612.02563) · [`hexagon:2612.00709`](https://hexagonmath.org/2612.00709v1) · [`paper/paper.pdf`](paper/paper.pdf) (LaTeX source in [`paper/paper.tex`](paper/paper.tex))

A self-contained, axiom-free Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization framework for **first-order ZFC**, **Gödel's constructible universe $L$**, **Kunen-style countable-model set forcing**, and **measurable-cardinal combinatorics**, instantiated with complete, kernel-verified independence proofs of three landmark problems from Paul Erdős's combinatorial set theory:

1. **Erdős Problem #1127 (unconditional ZFC independence)**: partitioning Euclidean space $\mathbb{R}^n$ ($n \ge 1$) into countably many sets each having all pairwise distances distinct is equivalent to $\mathsf{CH}$ (Erdős–Kakutani 1943, Davies 1972, Kunen 1987) and unconditionally independent of $\mathsf{ZFC}$ via $L^M$ and c.c.c. Cohen forcing $\operatorname{Add}(\omega, \omega_2)$.
2. **Erdős Problem #623 (ZFC independence relative to $\operatorname{Con}(\mathsf{ZFC} + \mathsf{MC})$)**: the existence of an infinite free subset for every finitary set mapping $f : [X]^{<\omega} \to X$ on a set $X$ of cardinality $\aleph_\omega$ fails in $L^M$ (Koepke 1984) and holds in a two-step Prikry + Levy-collapse product extension of a model with a measurable cardinal (Koepke 1984, Komjáth 1988).
3. **Erdős Problem #474 (ZFC independence relative to $\operatorname{Con}(\mathsf{ZFC} + \mathsf{MC})$)**: the negative square-bracket partition relation $2^{\aleph_0} \not\to [\aleph_1]^2_3$ holds under $\mathsf{CH}$ and hence in $L^M$ (Erdős 1954, Erdős–Hajnal–Rado 1965), while its negation $2^{\aleph_0} \to [\aleph_1]^2_3$ holds in Shelah's (1988) two-step forcing extension starting from a measurable cardinal.

---

## Scope and Mathematical Honesty

- **Classical theorems formalized, no new ZFC theorems claimed**: all underlying mathematical independence results are peer-reviewed theorems of Erdős, Kakutani, Davies, Kunen, Gödel, Cohen, Hajnal, Rado, Koepke, Komjáth, Prikry, Rowbottom, and Shelah. This repository contributes the unified Lean 4 formalization architecture, verified semantic faithfulness bridges to Mathlib, and complete kernel-checked proofs.
- **Exact consistency hypotheses**:
  - Erdős #1127 is proved unconditionally independent of $\mathsf{ZFC}$ (from $\operatorname{Con}(\mathsf{ZFC})$, itself proved unconditionally via Mathlib's `ZFSet.{0}`).
  - Erdős #623 and Erdős #474 are proved independent of $\mathsf{ZFC}$ relative to $\operatorname{Con}(\mathsf{ZFC} + \mathsf{MC})$, where `MC_sentence` faithfully encodes the existence of a measurable cardinal in `ZFSet`. In particular, Erdős #474 formalizes Shelah's refereed 1988 measurable-cardinal construction (`Israel J. Math.` 62, 1988, §2, Theorem 2.1), where $2^{\aleph_0} \ge \kappa$ in the final generic extension.
- **Zero shortcuts**: zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`/`implemented_by`/`@[extern]`, zero custom axioms. Every flagship theorem depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` and passes fresh transitive kernel replay via `lake env leanchecker --fresh`.

---

## Architecture and Quantitative Summary

All three libraries share the exact same Lean toolchain (`leanprover/lean4:v4.36.0`) and Mathlib pin (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), with `autoImplicit = false` and `relaxedAutoImplicit = false`.

| Component / Case Study | Files | Raw LOC | Consistency Strength | Key Verified Theorems |
| :--- | ---: | ---: | :--- | :--- |
| **Shared 16-Module Universal Core** (`Model/`, `Constructible/`, `Forcing/`) | 16 | 20,491 | — | `LModel_models_ZFC`, `condensation_L`, `truth_lemma`, `forcingExt_models_ZFC`, `kappaCC_preserves_cardinals_ge`, `kappaClosed_preserves_cardinals_le` |
| **Shared Measurable-Cardinal Core** (`NormalMeasure.lean`) | 1 | 2,515 | — | `measurable_isStronglyInaccessible`, `exists_normal_ultrafilter`, `diagInter_mem_normal`, `rowbottom_fin_hom`, `rowbottom_regressive_tail` |
| **Erdős #1127** (`Erdos1127/`) | 36 | 46,580 | Unconditional (`Con(ZFC)`) | `erdos1127_iff_CH`, `erdos1127_sentence_faithful`, `models_E1127_iff_CH`, `erdos1127_relative_consistency`, `erdos1127_independent` |
| **Erdős #623** (`Erdos623/`) | 38 | 50,917 | Relative (`Con(ZFC + MC)`) | `erdos623_iff_FrOmega`, `erdos623_sentence_faithful`, `MC_sentence_faithful`, `erdos623_not_provable`, `erdos623_consistent_pos`, `erdos623_independent` |
| **Erdős #474** (`Erdos474/`) | 42 | 50,400 | Relative (`Con(ZFC + MC)`) | `erdos474_iff_not_squareBracket`, `ch_implies_erdos474`, `erdos474_sentence_faithful`, `MC_sentence_faithful`, `erdos474_not_refutable`, `erdos474_consistent_neg`, `erdos474_independent` |
| **Combined (raw / whole-module deduplicated)** | 116 / 83 | 147,897 / 104,527 | — | ~98,800 effective unique LOC after also factoring shared `Syntax`/`Faithfulness`/`Bridge` bases |

---

## Flagship Formalized Statements

### 1. First-Order $\mathsf{ZFC}$ & Faithfulness (All Three Libraries)
- `L_ZFC.ZFC_consistent : Consistent ZFC` (witnessed by Mathlib's `ZFSet.{0}`).
- `L_ZFC.exists_countable_model_of_consistent`: Downward Löwenheim–Skolem producing a countable nonempty model in `Type 0` for any consistent `T ⊇ ZFC`.
- Exact faithfulness bridges in `ZFSet.{0}`:
  - `(ZFSet.{0} ⊨ E1127_sentence) ↔ Erdos1127Statement` and `(ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis`
  - `(ZFSet.{0} ⊨ E623_sentence) ↔ Erdos623Statement.{0}` and `(ZFSet.{0} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{0}`
  - `(ZFSet.{0} ⊨ E474_sentence) ↔ Erdos474Statement` and `(ZFSet.{u} ⊨ MC_sentence) ↔ ExistsMeasurableCardinal.{u}`

### 2. Erdős Problem #1127 (`Erdos1127.Main`)
```lean
theorem erdos1127_iff_CH : Erdos1127Statement ↔ ContinuumHypothesis
theorem models_E1127_iff_CH {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    (N ⊨ E1127_sentence) ↔ (N ⊨ CH_sentence)
theorem erdos1127_relative_consistency :
    Consistent ZFC →
      Consistent (insert E1127_sentence ZFC) ∧ Consistent (insert (∼ E1127_sentence) ZFC)
theorem erdos1127_independent :
    ¬ (ZFC ⊨ᵇ E1127_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E1127_sentence)
```

### 3. Erdős Problem #623 (`Erdos623.Main`)
```lean
theorem erdos623_iff_FrOmega :
    Erdos623Statement.{u} ↔ Fr.{u} (Cardinal.aleph Ordinal.omega0) Cardinal.aleph0 Cardinal.aleph0
theorem erdos623_not_provable : ¬ (ZFC ⊨ᵇ E623_sentence)
theorem erdos623_consistent_pos :
    Consistent (insert MC_sentence ZFC) → Consistent (insert E623_sentence ZFC)
theorem erdos623_independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E623_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E623_sentence)
```

### 4. Erdős Problem #474 (`Erdos474.Main`)
```lean
theorem erdos474_iff_not_squareBracket :
    Erdos474Statement ↔ ¬ SquareBracket.{0} (2 ^ ℵ₀) (aleph 1) 3 2
theorem ch_implies_erdos474 :
    ((2 ^ ℵ₀ : Cardinal.{0}) = aleph 1) → Erdos474Statement
theorem erdos474_not_refutable : ¬ (ZFC ⊨ᵇ ∼ E474_sentence)
theorem erdos474_consistent_neg :
    Consistent (insert MC_sentence ZFC) → Consistent (insert (∼ E474_sentence) ZFC)
theorem erdos474_independent :
    Consistent (insert MC_sentence ZFC) →
      ¬ (ZFC ⊨ᵇ E474_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ E474_sentence)
```

---

## Reproduction and Verification

Requires `elan` (which automatically fetches `leanprover/lean4:v4.36.0` from `lean-toolchain`).

```bash
# Verify pinned release artifact checksums (paper source/PDF, metadata, Lean entrypoints)
sha256sum -c SHA256SUMS.txt

lake exe cache get
lake --wfail build

# Independent zero-wrapper statement & axiom audits
lake env lean Audit1127.lean
lake env lean Audit623.lean
lake env lean Audit474.lean

# Fresh-environment transitive kernel replay (single-root invocations)
lake env leanchecker --fresh Erdos1127
lake env leanchecker --fresh Audit1127
lake env leanchecker --fresh Erdos623
lake env leanchecker --fresh Audit623
lake env leanchecker --fresh Erdos474
lake env leanchecker --fresh Audit474
```

Every audited declaration prints strictly:
```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Release History and Artifact Provenance

- **`v1.1.0` (2026-12-27)**: Synchronizes `paper/paper.tex` and `paper/paper.pdf` directly in git prior to tagging so that the repository, GitHub Release attachment, Zenodo, aiXiv, and Hexagon carry the exact same PDF byte-for-byte; adds `SHA256SUMS.txt` (enforced in CI); updates paper and README module/LOC/audit tables to match the unified repository (`116` Lean files, `147,897` raw LOC, `104,527` whole-module deduplicated LOC, `67` `#print axioms` declarations across `Audit1127.lean`, `Audit623.lean`, and `Audit474.lean`); eliminates all LaTeX warnings and overfull/underfull boxes. Zero Lean proof files were modified between `v1.0.0` and `v1.1.0`.
- **`v1.0.0` (2026-12-07, immutable tag `40dd04bfb167739d3a1ee3e49848596340edcdcb`, Zenodo `10.5281/zenodo.24947274`)**: Preserved unchanged for historical integrity. Two PDF builds exist for `v1.0.0`, differing solely in line 60 of `paper/paper.tex` (the author footnote pinning the `v1.0.0` tag URL and commit SHA, with zero changes to any theorem, proof, or Lean file):
  - **Git tag `v1.0.0` tree**: `paper/paper.tex` (`85,957` bytes, SHA-256 `13e6d6225630de852085b4535eb5a02cef267e4ca463e3daf86c91a074f57912`) compiled to `paper/paper.pdf` (`777,474` bytes, SHA-256 `5fce7e94009905224837373bc6d528bf3bb1105ae42c1fdb3c3ec7cfc5a654b2`).
  - **GitHub Release `v1.0.0` attachment / aiXiv `2612.02563` / Zenodo `24947274`**: `paper.pdf` (`772,296` bytes, SHA-256 `cdd196da92f0efaee37499759dd05806cb85843f016bbb7e5e6b1edea76697ef`), recompiled from `hexagon-source.zip` (`27,083` bytes, SHA-256 `ca11458443bd64e006c819a715fe739db29700022fa8fe1d9168959d8be4fee9`).

---

## Verification and Citation

This formalization and accompanying technical report are authored by **Chucheng Xiang** (`xcc2020@mail.ustc.edu.cn`, ORCID [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528)). Every formal theorem is mechanically verified by the Lean 4.36.0 kernel and replayed from scratch via `leanchecker --fresh`, depending strictly on `[propext, Classical.choice, Quot.sound]`.

See [`CITATION.cff`](CITATION.cff) for machine-readable citation metadata.

## License

Released under the [Apache License 2.0](LICENSE). Copyright 2026 Chucheng Xiang.
