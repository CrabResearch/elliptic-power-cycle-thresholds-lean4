# elliptic-power-cycle-thresholds-lean4

Lean 4 (`v4.34.1`) formalization for *Degree thresholds for algebraic cycles on powers of ordinary elliptic curves* (Concept DOI `10.5281/zenodo.25708743`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), `CrabResearch/hodge-cycles-shared-lean4` (`140f7a5df806b6453377e95ed0406ebf7a92ba36`), `CrabResearch/cm-orbit-small-hodge-lean4` (`f2d66377a215e6b622de2a73302532b13c8af992`), `CrabResearch/schoen-cup-weil-ranks-lean4` (`40a4613873b24d9b658a774944c0ab0392253bfb`).
- **Verify root**: `EllipticThresholds.VerifyRoot`
- **Audited endpoints** (`EllipticThresholds/AxiomAudit.lean`):
  - `Proofs.EllipticThresholds.ET_ASM.paperG_theorem_1_1`
  - `Proofs.EllipticThresholds.ET_ASM.paperG_theorem_2_1`
  - `Proofs.EllipticThresholds.ET_ASM.paperG_middle_ranks`
  - `Proofs.EllipticThresholds.ET_ASM.paperG_section_7_prime_density`
  - `Proofs.EllipticThresholds.ET_ASM.paperG_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
