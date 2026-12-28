import Proofs.EllipticThresholds.ET_A4_PrimeDensity
import Proofs.EllipticThresholds.ET_G2_FiberAndNef

/-!
# Degree thresholds for algebraic cycles on powers of ordinary elliptic curves

The two imports bring together A1–A4 and G1–G2. The surface and higher-power
statements quantify over the geometric data of G1 and G2. Only the prime
corollary uses distribution hypotheses. In particular the geometric data
are needed just on the individual generators, even for the assertion about
the least degree of an effective cycle with integral multiplicities.

The order discriminant is a negative integer. Throughout the estimates,
`R.Δ p` denotes its absolute value as a real number.
-/

noncomputable section
namespace Proofs.EllipticThresholds.ET_ASM

open Module Proofs.Shared.SH_G4
open ET_A1 ET_A2 ET_A3 ET_A4 ET_G1 ET_G2

universe vι

/-! ## The square -/

/-- The lattice calculation, its realization by a single reduced curve,
and the three rows with their Frobenius data and effective minima. -/
structure Theorem11 : Prop where
  lattice : ∀ O : ImaginaryOrder, IsLeast (degH '' newClasses O)
    (↑⌈2 * Real.sqrt ↑⌈(O.disc.natAbs : ℝ) / 4⌉₊⌉₊ : ℤ)
  surface : ∀ {O : ImaginaryOrder} {ι : Type*} {Z : ι → H2 O}, Surface Z →
    IsLeast (newDegrees Z) (↑⌈2 * Real.sqrt ↑⌈(O.disc.natAbs : ℝ) / 4⌉₊⌉₊ : ℤ) ∧
    ∃ i, Z i = balanced O (threshold O.disc.natAbs) ∧ Primitive (Z i) ∧
      rationalCoords (Z i) ∉ oldSpan O ∧ degH (Z i) = (threshold O.disc.natAbs : ℤ)
  arithmetic : openingCurve.j = -6912 / 23 ∧
    TableRow 29 (-7) 67 9 ∧ TableRow 31 (-3) 115 11 ∧ TableRow 41 (-9) 83 10
  reductions : SurfaceRow 29 (-7) 9 ∧ SurfaceRow 31 (-3) 11 ∧ SurfaceRow 41 (-9) 10

/-- Theorem 1.1, including attainment and the example in §§1,3. -/
theorem paperG_theorem_1_1 : Theorem11 where
  lattice O := by rw [← threshold_eq_ceil]; exact lattice_min_degree O
  surface := theorem_1_1_surface_rr_and_primitive
  arithmetic := section_1_table
  reductions := surface_table

/-! ## Fixed signed intervals and absolute normalized traces -/

def signedTrace (R : Reductions) (p : ℕ) : ℝ := (R.a p : ℝ) / (2 * Real.sqrt p)

def signedBand (R : Reductions) (l u : ℝ) (p : ℕ) : Prop :=
  R.good p ∧ l ≤ signedTrace R p ∧ signedTrace R p ≤ u

/-- Distribution function on [-1,1] of the signed semicircle law. -/
def signedMass (x : ℝ) : ℝ :=
  1/2 + (Real.arcsin x + x * Real.sqrt (1-x^2)) / Real.pi

def SignedSatoTate (R : Reductions) : Prop :=
  ∀ l u : ℝ, -1 ≤ l → l ≤ u → u ≤ 1 →
    PrimeDensity (signedBand R l u) (signedMass u - signedMass l)

private theorem disjoint_density {P Q : ℕ → Prop} {x y : ℝ}
    (hP : PrimeDensity P x) (hQ : PrimeDensity Q y) (hd : ∀ p, P p → Q p → False) :
    PrimeDensity (fun p => P p ∨ Q p) (x+y) := by
  classical
  have he : primeRatio (fun p => P p ∨ Q p) = fun n => primeRatio P n + primeRatio Q n := by
    funext n
    have h : Disjoint ((primesThrough n).filter P) ((primesThrough n).filter Q) :=
      Finset.disjoint_left.mpr fun p hp hq =>
        hd p (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    unfold primeRatio
    rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint h]
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (primesThrough n).card)
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [PrimeDensity, he]
  exact Filter.Tendsto.add hP hQ

/-- Reflect the positive interval. When the lower endpoint is zero the
two closed intervals meet, so use a single signed interval in that case. -/
theorem signed_to_absolute_sato_tate {R : Reductions} (h : SignedSatoTate R) :
    SatoTate R := by
  intro l u hl hlu hu
  have habs (p : ℕ) : R.absTrace p = |signedTrace R p| := by
    rw [Reductions.absTrace, signedTrace, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)]
  rcases hl.eq_or_lt with hzero | hpos
  · subst l
    have he : R.band 0 u = signedBand R (-u) u := by
      funext p
      simp only [Reductions.band, habs, abs_nonneg, true_and, abs_le, signedBand]
    rw [he, show stMass u - stMass 0 = signedMass u - signedMass (-u) by
      simp [stMass, signedMass, Real.arcsin_neg]; ring]
    exact h (-u) u (by linarith) (by linarith) hu
  have he : R.band l u = fun p => signedBand R l u p ∨ signedBand R (-u) (-l) p := by
    funext p
    apply propext
    simp only [Reductions.band, habs, signedBand]
    rcases le_total 0 (signedTrace R p) with hp | hp
    · rw [abs_of_nonneg hp]
      exact ⟨Or.inl, fun h' => h'.elim id (fun hn => by linarith [hn.2.2])⟩
    · rw [abs_of_nonpos hp]
      constructor
      · rintro ⟨hg,hd,he⟩
        exact .inr ⟨hg, by linarith, by linarith⟩
      · rintro (⟨_,hd,_⟩ | ⟨hg,hd,he⟩)
        · linarith
        · exact ⟨hg, by linarith, by linarith⟩
  rw [he, show stMass u - stMass l =
      (signedMass u - signedMass l) + (signedMass (-l) - signedMass (-u)) by
    simp only [stMass, signedMass, Real.arcsin_neg, neg_sq]; ring]
  exact disjoint_density (h l u (by linarith) hlu hu)
    (h (-u) (-l) (by linarith) (by linarith) (by linarith))
    (fun _ hp hn => by linarith [hp.2.1, hn.2.2])

/-- The two signs of the discriminant used in §§6–7. -/
theorem discriminant_convention (R : Reductions) (p : ℕ) :
    (R.order p).disc < 0 ∧ R.Δ p = ((R.order p).disc.natAbs : ℝ) ∧
      R.Δ p = |((R.order p).disc : ℝ)| := by
  refine ⟨(R.order p).negative, rfl, ?_⟩
  rw [Reductions.Δ, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-! ## Individual cycles and integral multiplicities -/

variable {m r p j : ℕ} {O : ImaginaryOrder}
variable {K k H : Type*} [Field K] [Field k] [Algebra k K] [AddCommGroup H] [Module k H]

/-- Preserve the integral degree when passing to split coordinates. -/
def image (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop) : Cycles K m r :=
  fun d X => ∃ y, A d y ∧ a y = X

/-- The geometric input on one ordinary fibre. Only the generators A
are tested by the operations of §5. -/
structure FibreData (O : ImaginaryOrder) (p : ℕ)
    (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop) where
  ι : Type*
  Z : ι → H2 O
  surface : Surface Z
  splitting : Splitting O K
  products : ExternalProducts Z splitting a A
  baseChange : Function.Bijective (a.liftBaseChange K)
  fibre : ∀ d y, A d y → FibreRealization splitting p d (a y)

variable [CharZero K] {a : H →ₗ[k] ExteriorZero K m r} {A : ℕ → H → Prop}

/-- Pass directly from the general fibre calculation to the individual
cycle comparison used in the prime theorem. -/
theorem FibreData.realization (F : FibreData O p a A) :
    CycleRealization O p (image a A) :=
  realization_of_cycle_map F.surface F.splitting a A F.products
    (fun d y h => (section_5_fiber_intersection_extraction (F.fibre d y h)).1)

/-- A nonzero component of an effective sum survives on some summand. -/
theorem detected_summand (l : Fin (r+1)) {d : ℕ} {x : H} (hx : EffectiveSum A d x)
    (hn : (decomposition K m r).symm (a x) l ≠ 0) :
    ∃ e ∈ layerDegrees (image a A) l, e ≤ d := by
  induction hx with
  | zero => simp at hn
  | @add b c y z hy _ ih =>
    by_cases h : (decomposition K m r).symm (a y) l = 0
    · rw [map_add, map_add, Pi.add_apply, h, zero_add] at hn
      obtain ⟨e,he,hle⟩ := ih hn
      exact ⟨e, he, hle.trans (Nat.le_add_left _ _)⟩
    · exact ⟨b, ⟨_, ⟨y,hy,rfl⟩, h⟩, Nat.le_add_right _ _⟩

/-- The individual minimum is unchanged by finite sums with repetition. -/
theorem isLeast_effective_iff (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop)
    (l : Fin (r+1)) (d : ℕ) :
    IsLeast (layerDegrees (image a A) l) d ↔
      IsLeast (layerDegrees (image a (EffectiveSum A)) l) d := by
  have inc : layerDegrees (image a A) l ⊆ layerDegrees (image a (EffectiveSum A)) l := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,hn⟩
    exact ⟨_,⟨y,by simpa using EffectiveSum.add hy (.zero : EffectiveSum A 0 0),rfl⟩,hn⟩
  constructor
  · refine fun h => ⟨inc h.1, ?_⟩
    rintro _ ⟨_,⟨y,hy,rfl⟩,hn⟩
    obtain ⟨e,he,hle⟩ := detected_summand l hy hn
    exact (h.2 he).trans hle
  · intro h
    obtain ⟨_,⟨y,hy,rfl⟩,hn⟩ := h.1
    obtain ⟨e,he,hle⟩ := detected_summand l hy hn
    exact ⟨le_antisymm hle (h.2 (inc he)) ▸ he, fun _ hx => h.2 (inc hx)⟩

/-! ## The two-sided filtration and descent -/

omit [CharZero K] in
private theorem splitSpan_mono {B : ℕ → H → Prop} {D : ℝ}
    (h : Wk k A D ≤ Wk k B D) : splitSpan a A D ≤ splitSpan a B D := by
  have hb : Wk k B D ≤ ((splitSpan a B D).restrictScalars k).comap a := by
    apply Submodule.span_le.mpr
    exact fun y hy => Submodule.subset_span ⟨y,hy,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact hb (h (Submodule.subset_span hy))

omit [CharZero K] in
theorem splitSpan_effective (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop) (D : ℝ) :
    splitSpan a (EffectiveSum A) D = splitSpan a A D :=
  le_antisymm (splitSpan_mono (effective_span k A D).le)
    (splitSpan_mono (effective_span k A D).ge)

/-- At a given cutoff the same basis of individual generators computes
the full rank over k and over K. Each AtLayer includes both span equalities,
the dimension over k and the middle intersection pairing when m = 2r. -/
structure Layer (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop) (D : ℝ) (j : ℕ) :
    Prop where
  individual : AtLayer a A D j
  sums : AtLayer a (EffectiveSum A) D j
  basis : ∃ y : Fin (u m r 0 - u m r (j+1)) → H,
    (∀ i, y i ∈ small A D) ∧ LinearIndependent k y ∧
    Submodule.span k (Set.range y) = Wk k A D ∧ LinearIndependent K (a ∘ y) ∧
    Submodule.span K (Set.range (a ∘ y)) = Vle K m r j

theorem layer_of_descent (ha : Function.Bijective (a.liftBaseChange K)) {D : ℝ}
    (L : AtLayer a A D j) : Layer a A D j :=
  ⟨L, at_layer ha ((splitSpan_effective a A D).trans L.split),
    (basis_descent ha _ L.split (cumulative_dimension K m r j)).2.2⟩

/-- An inhabited closed interval with the filtration identified at every
real cutoff in it, including both endpoints. -/
def Window (O : ImaginaryOrder) (a : H →ₗ[k] ExteriorZero K m r)
    (A : ℕ → H → Prop) (j : ℕ) : Prop :=
  cutoff O m r j ≤ lowerCutoff O r j ∧
    ∀ D : ℝ, cutoff O m r j ≤ D → D ≤ lowerCutoff O r j → Layer a A D j

/-- Both inclusions hold for every order. Only simultaneous nonemptiness
needs a size hypothesis. The final layer has no upper endpoint. -/
structure Filtration (O : ImaginaryOrder) (a : H →ₗ[k] ExteriorZero K m r)
    (A : ℕ → H → Prop) : Prop where
  upper : ∀ j ≤ min r (m-r), Vle K m r j ≤ splitSpan a A (cutoff O m r j) ∧
    ((Vle K m r j).restrictScalars k).comap a ≤ Wk k A (cutoff O m r j)
  lower : ∀ j < min r (m-r), splitSpan a A (lowerCutoff O r j) ≤ Vle K m r j ∧
    Wk k A (lowerCutoff O r j) ≤ ((Vle K m r j).restrictScalars k).comap a
  interval : ∀ j < min r (m-r), ∀ D : ℝ, cutoff O m r j ≤ D →
    D ≤ lowerCutoff O r j → Layer a A D j
  windows : (upperConstant m r / lowerConstant r)^2 ≤ (O.disc.natAbs : ℝ) →
    ∀ j < min r (m-r), Window O a A j
  last : ∀ D : ℝ, cutoff O m r (min r (m-r)) ≤ D →
    Layer a A D (min r (m-r)) ∧ Wk k A D = ⊤ ∧ Wk k (EffectiveSum A) D = ⊤ ∧
      splitSpan a A D = ⊤ ∧ finrank k (Wk k A D) = u m r 0
  effective : ∀ D, Wk k (EffectiveSum A) D = Wk k A D ∧
    splitSpan a (EffectiveSum A) D = splitSpan a A D
  minima : ∀ (l : Fin (r+1)) (d : ℕ), IsLeast (layerDegrees (image a A) l) d ↔
    IsLeast (layerDegrees (image a (EffectiveSum A)) l) d

theorem FibreData.filtration (F : FibreData O p a A) {e : ℕ} {b : ℤ}
    (hp : p.Prime) (he : 0 < e) (hdiv : O.disc ∣ b^2 - 4*(p : ℤ)^e)
    (hb : ¬(p : ℤ) ∣ b) : Filtration O a A := by
  obtain ⟨_,_,_,_,hu,hl,hwin,htop⟩ := section_7_difference_map_nef_bound hp he hdiv hb
    F.surface F.products F.baseChange F.fibre
  have inside (l : ℕ) (hl : l < min r (m-r)) (D : ℝ)
      (h₁ : cutoff O m r l ≤ D) (h₂ : D ≤ lowerCutoff O r l) : Layer a A D l :=
    layer_of_descent F.baseChange (hwin l hl D h₁ h₂)
  refine ⟨hu,hl,inside,fun h l hlt => ⟨interval_nonempty O m r h l, inside l hlt⟩,
    ?_,fun D => ⟨effective_span k A D, splitSpan_effective a A D⟩,isLeast_effective_iff a A⟩
  intro D hD
  obtain ⟨L,ht⟩ := htop D hD
  exact ⟨layer_of_descent F.baseChange L, ht, (effective_span k A D).trans ht,
    L.split.trans (last_scale K m r), by
      rw [L.dimension, u_zero_of_gt (Nat.lt_succ_self _), Nat.sub_zero]⟩

/-- The constants and dimensions are independent of the order, the
characteristic and the particular cycle class map. -/
structure Theorem21 : Prop where
  constants : ∀ m r, 0 < upperConstant m r ∧ 0 < lowerConstant r
  dimensions : ∀ (K : Type*) [Field K] [CharZero K] (m r j : ℕ),
    finrank K (V K m r j) = u m r j - u m r (j+1) ∧
    finrank K (Vle K m r j) = u m r 0 - u m r (j+1)
  filtration : ∀ {K k H : Type*} [Field K] [CharZero K] [Field k] [Algebra k K]
    [AddCommGroup H] [Module k H] {m r p e : ℕ} {b : ℤ} {O : ImaginaryOrder}
    {a : H →ₗ[k] ExteriorZero K m r} {A : ℕ → H → Prop},
    FibreData.{_, _, _, vι} O p a A → p.Prime → 0 < e → O.disc ∣ b^2 - 4*(p : ℤ)^e →
      ¬(p : ℤ) ∣ b → Filtration O a A

/-- Theorem 2.1 over any ordinary prime power, with full descent. -/
theorem paperG_theorem_2_1 : Theorem21 where
  constants m r := ⟨upperConstant_pos m r, lowerConstant_pos r⟩
  dimensions K _ _ m r j := ⟨sl2_dim_formula K m r j, cumulative_dimension K m r j⟩
  filtration F hp he hdiv hb := F.filtration hp he hdiv hb

/-! ## Middle ranks and specialization of the invariant layer -/

/-- The alternating generators, with all point and whole-curve positions
restored. For a block with 2b odd slots the cost before framing is 2^b. -/
structure InvariantLayer (S : Splitting O K) (m r : ℕ) : Prop where
  span : Submodule.span K (generators m r 0 (1 : K)) = Vle K m r 0
  fixed : ∀ x : ExteriorZero K m r, x ∈ Vle K m r 0 ↔ ∀ B, Fixed (x B)
  diagrams : ∀ x ∈ generators m r 0 (1 : K), ∃ (B : Block m r) (f : Sites m → K),
    Diagram B.odd B.half f ∧
    oddPart B.odd (homogeneous B.odd B.half f) ∈ products S r B.odd (2^B.half) ∧
    x = frame K B * oddPart B.odd (homogeneous B.odd B.half f)
  realized : Vle K m r 0 ≤ W (productCycles S m r) (cutoff O m r 0)

/-- The first paragraph on reduction in §7. Nonintegrality of the opening
j-invariant is explicit. The description of V₀ works for every splitting. -/
theorem opening_curve_V0 (K : Type*) [Field K] [CharZero K] :
    openingCurve.j = -6912 / 23 ∧ (∀ n : ℤ, openingCurve.j ≠ (n : ℚ)) ∧
    ∀ {O : ImaginaryOrder} (S : Splitting O K) (m r : ℕ), InvariantLayer S m r := by
  refine ⟨section_1_table.1, ?_, ?_⟩
  · intro n hn
    rw [section_1_table.1] at hn
    have he : (-6912 : ℤ) = n * 23 := by
      exact_mod_cast (div_eq_iff (by norm_num : (23 : ℚ) ≠ 0)).mp hn
    omega
  intro O S m r
  have hs := invariant_specialization K m r
  have diagrams : ∀ x ∈ generators m r 0 (1 : K), ∃ (B : Block m r) (f : Sites m → K),
      Diagram B.odd B.half f ∧
      oddPart B.odd (homogeneous B.odd B.half f) ∈ products S r B.odd (2^B.half) ∧
      x = frame K B * oddPart B.odd (homogeneous B.odd B.half f) := by
    rintro x ⟨B,_,f,hd,he,hz⟩
    have hp := diagram_product (j := 0) S r hd (by simpa using B.size)
    refine ⟨B, f, hd, by simpa using hp, ?_⟩
    have hf := frame_diagram B f
    funext C
    by_cases h : C = B
    · subst C
      rw [he, hf.1]
      simp [construct]
    · rw [hz C h, hf.2 C h]
  refine ⟨hs, fun x => by rw [← hs]; exact invariant_span_global x, diagrams, ?_⟩
  rw [← hs]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨B,f,_,hp,rfl⟩ := diagrams x hx
  exact frame_products B hp (by simpa using term_bound (j := 0) O B (Nat.zero_le _) le_rfl)

/-- Sizes of nonsingular integral intersection matrices on individual
generators of degree at most D. -/
def intersectionSizes (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop)
    (D : ℝ) (hm : m = 2*r) : Set ℕ :=
  {n | ∃ (x : Fin n → H) (M : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, x i ∈ small A D) ∧ (∀ i l, (M i l : K) = middlePair hm (a (x i)) (a (x l))) ∧
    M.det ≠ 0}

/-- All nine numerical dimensions, their interpretation on generators,
and the integral rank when the entries are compared with intersections. -/
structure MiddleRanks : Prop where
  dimensions : ∀ (K : Type*) [Field K] [CharZero K],
    (finrank K (Vle K 2 1 0), finrank K (Vle K 2 1 1)) = (3,4) ∧
    (finrank K (Vle K 4 2 0), finrank K (Vle K 4 2 1), finrank K (Vle K 4 2 2)) =
      (20,35,36) ∧
    (finrank K (Vle K 6 3 0), finrank K (Vle K 6 3 1), finrank K (Vle K 6 3 2),
      finrank K (Vle K 6 3 3)) = (175,364,399,400)
  table : ∀ {K k H : Type*} [Field K] [Field k] [Algebra k K] [AddCommGroup H] [Module k H]
    {m r j n : ℕ} {a : H →ₗ[k] ExteriorZero K m r} {A : ℕ → H → Prop} {D : ℝ},
    AtLayer a A D j → (m,r,j,n) ∈ middleTable →
      finrank k (Wk k A D) = n ∧ ∃ hm : m = 2*r, MiddleRank a A D n hm
  integral : ∀ {K k H : Type*} [Field K] [CharZero K] [Field k] [Algebra k K]
    [AddCommGroup H] [Module k H] {m r j : ℕ}
    {a : H →ₗ[k] ExteriorZero K m r} {A : ℕ → H → Prop} {D : ℝ},
    AtLayer a A D j → ∀ hm : m = 2*r,
    (∀ x ∈ small A D, ∀ y ∈ small A D, ∃ z : ℤ, (z : K) = middlePair hm (a x) (a y)) →
    IsGreatest (intersectionSizes a A D hm) (u m r 0 - u m r (j+1))
  opening : ∀ (K : Type*) [Field K] [CharZero K],
    openingCurve.j = -6912 / 23 ∧ (∀ n : ℤ, openingCurve.j ≠ (n : ℚ)) ∧
    ∀ {O : ImaginaryOrder} (S : Splitting O K) (m r : ℕ), InvariantLayer S m r

/-- The middle table applies both inside the closed windows and at the
last scale, using the corresponding AtLayer from Theorem 2.1. -/
theorem paperG_middle_ranks : MiddleRanks where
  dimensions K _ _ := (ET_A3.middle_dimensions K).2
  table L h := ET_G2.table_ranks L h
  integral L hm hint := ET_G2.intersection_rank L hm hint
  opening := opening_curve_V0

/-! ## One set of good ordinary primes -/

/-- One predicate on primes for both kinds of minima and all the windows.
The spaces H may vary with the reduction. SectionSeven includes ordinarity,
the discriminant bounds and the bounds for every positive layer. -/
structure GoodPrime (R : Reductions) {H : ℕ → Type*} [∀ p, AddCommGroup (H p)]
    [∀ p, Module k (H p)] (a : ∀ p, H p →ₗ[k] ExteriorZero K m r)
    (A : ∀ p, ℕ → H p → Prop) (ε : ℝ) (p : ℕ) : Prop where
  individual : SectionSeven R (fun q => image (a q) (A q)) ε p
  effective : SectionSeven R (fun q => image (a q) (EffectiveSum (A q))) ε p
  sign : (R.order p).disc < 0 ∧ R.Δ p = ((R.order p).disc.natAbs : ℝ) ∧
    R.Δ p = |((R.order p).disc : ℝ)|
  size : (upperConstant m r / lowerConstant r)^2 ≤ R.Δ p
  filtration : Filtration (R.order p) (a p) (A p)
  windows : ∀ j < min r (m-r), Window (R.order p) (a p) (A p) j

/-- The analytic hypotheses refer only to the fixed curve. GRH enters
through the Cojocaru–Fitzpatrick index estimate. Sato–Tate is stated on
fixed signed intervals. Both are separate from the fibre data. -/
structure PrimeCorollary : Prop where
  symmetry : ∀ {R : Reductions}, SignedSatoTate R → SatoTate R
  density : ∀ {R : Reductions} {K k : Type*} [Field K] [CharZero K] [Field k] [Algebra k K]
    {H : ℕ → Type*} [∀ p, AddCommGroup (H p)] [∀ p, Module k (H p)] {m r : ℕ},
    R.GRHIndexBound → SignedSatoTate R → 0 < r → r < m →
    ∀ (a : ∀ p, H p →ₗ[k] ExteriorZero K m r) (A : ∀ p, ℕ → H p → Prop),
    (∀ p, R.Ordinary p → FibreData.{_, _, _, vι} (R.order p) p (a p) (A p)) →
    ∀ ε : ℝ, 0 < ε → PrimeDensity (GoodPrime R a A ε) 1 ∧
      {p | p.Prime ∧ GoodPrime R a A ε p}.Infinite

/-- Conditional §7 corollary. Impose the single discriminant threshold
(C/c)² before transferring the minima, so every intermediate window is
nonempty on the very same density-one set, for any positive error. -/
theorem paperG_section_7_prime_density : PrimeCorollary where
  symmetry := signed_to_absolute_sato_tate
  density := by
    intro R K k _ _ _ _ H _ _ m r hGRH hST hr hrm a A F ε hε
    have hd : PrimeDensity (GoodPrime R a A ε) 1 := by
      apply density_one_mono (arbitrarily_large_thresholds hGRH
        (signed_to_absolute_sato_tate hST) hr hrm (fun p => image (a p) (A p))
        (fun p ho => (F p ho).realization) hε ((upperConstant m r / lowerConstant r)^2)).1
      refine Filter.Eventually.of_forall fun p hp h => ?_
      obtain ⟨hsec,hsize,_⟩ := h
      have ho := hsec.1.1
      have hdiv : (R.order p).disc ∣ R.a p ^ 2 - 4*(p : ℤ)^1 := by
        rw [pow_one]
        exact (frobenius_discriminant ho).1
      have L := (F p ho).filtration hp (by decide : 0 < 1) hdiv ho.2.2
      refine ⟨hsec, ⟨hsec.1, ?_⟩, discriminant_convention R p, hsize, L, L.windows hsize⟩
      intro l hl0 hl
      obtain ⟨d,hmin,hbounds⟩ := hsec.2 l hl0 hl
      exact ⟨d, (L.minima l d).mp hmin, hbounds⟩
    exact ⟨hd, infinite_of_density_one hd⟩

/-- Paper G. Each projection is independently usable. In particular,
the statements for a single ordinary curve require no prime distribution
hypotheses. -/
theorem paperG_main : Theorem11 ∧ Theorem21 ∧ MiddleRanks ∧ PrimeCorollary :=
  ⟨paperG_theorem_1_1, paperG_theorem_2_1, paperG_middle_ranks, paperG_section_7_prime_density⟩

end Proofs.EllipticThresholds.ET_ASM
