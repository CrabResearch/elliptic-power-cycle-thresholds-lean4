import Proofs.EllipticThresholds.ET_A3_QuadraticForms
import Proofs.EllipticThresholds.ET_G1_SurfaceAndUpperBound

/-!
# Paper G, §7. Reduction of a fixed non-CM curve

The analytic inputs are stated at the level of the two cited distribution
theorems. The division-field GRH input is the index estimate of Cojocaru
and Fitzpatrick [2, Thm. 1]. Sato–Tate [1, Cor. 8.9] is used only on
**fixed** intervals of absolute normalized trace. Neither input involves
cycle degrees. Densities are relative to all rational primes, including
bad primes in the denominator.

The geometric inputs on each ordinary fibre are separated from these
distribution statements. We use ET_G1 for individual disjoint products,
ET_A2 for detection in the split exterior space, and ET_A3 for the cutoff
before taking spans.
-/

noncomputable section
open scoped Classical Topology
open Filter Finset Proofs.Shared.SH_G4
open QuadraticAlgebra (norm trace)
namespace Proofs.EllipticThresholds.ET_A4

open ET_A2 ET_A3 ET_G1

/-! ## Relative natural density and the cost of finite exceptions -/

def primesThrough (x : ℕ) := (range (x+1)).filter Nat.Prime

def primeRatio (P : ℕ → Prop) (x : ℕ) : ℝ :=
  ((primesThrough x).filter P).card / ((primesThrough x).card : ℝ)

def PrimeDensity (P : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (primeRatio P) atTop (𝓝 d)

theorem primeRatio_le_one (P : ℕ → Prop) (x : ℕ) : primeRatio P x ≤ 1 := by
  unfold primeRatio
  by_cases h : (primesThrough x).card = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast card_filter_le (primesThrough x) P

theorem finite_error (N : ℕ) :
    Tendsto (fun x => (N : ℝ) / (primesThrough x).card) atTop (𝓝 0) := by
  have he : ∀ x, (primesThrough x).card = Nat.primeCounting x :=
    fun x => (Nat.count_eq_card_filter_range Nat.Prime (x+1)).symm
  simp_rw [he]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting)

/-- Count a fixed test set from below, losing at most the exceptional
primes and a fixed initial segment. The cutoff N may depend on the test. -/
theorem primeRatio_compare {P E Q : ℕ → Prop} {N : ℕ}
    (h : ∀ p ≥ N, p.Prime → P p → ¬ E p → Q p) (x : ℕ) :
    primeRatio P x - primeRatio E x - (N : ℝ) / (primesThrough x).card ≤ primeRatio Q x := by
  let s := primesThrough x
  have hs : s.filter P ⊆ (s.filter Q ∪ s.filter E) ∪ range N := by
    intro p hp
    obtain ⟨hps,hP⟩ := mem_filter.mp hp
    by_cases hn : p < N
    · exact mem_union.mpr (.inr (mem_range.mpr hn))
    apply mem_union.mpr
    left
    by_cases he : E p
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hps,he⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr
      ⟨hps,h p (le_of_not_gt hn) (mem_filter.mp hps).2 hP he⟩))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hc
  unfold primeRatio
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm]
  exact_mod_cast hc

/-- A family of fixed tests with masses approaching one suffices. No
uniformity in the test, or rate in an equidistribution theorem, is needed. -/
theorem density_one_of_tests {E Q : ℕ → Prop} (hE : PrimeDensity E 0)
    (h : ∀ b : ℝ, b < 1 → ∃ (P : ℕ → Prop) (d : ℝ), b < d ∧ PrimeDensity P d ∧
      ∀ᶠ p in atTop, p.Prime → P p → ¬ E p → Q p) : PrimeDensity Q 1 := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun x =>
    (primeRatio_le_one Q x).trans_lt hb⟩
  obtain ⟨P,d,hd,hP,himp⟩ := h b hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp himp
  have ht := ((Tendsto.sub hP hE).sub (finite_error N)).eventually_const_lt
    (show b < d - 0 - 0 by simpa using hd)
  exact ht.mono fun x hx => hx.trans_le (primeRatio_compare hN x)

theorem density_empty : PrimeDensity (fun _ => False) 0 := by
  unfold PrimeDensity primeRatio
  simp

theorem density_one_mono {P Q : ℕ → Prop} (hP : PrimeDensity P 1)
    (h : ∀ᶠ p in atTop, p.Prime → P p → Q p) : PrimeDensity Q 1 :=
  density_one_of_tests density_empty fun _ hb =>
    ⟨P,1,hb,hP,h.mono fun _ hp hpr hpp _ => hp hpr hpp⟩

theorem infinite_of_density_one {P : ℕ → Prop} (h : PrimeDensity P 1) :
    {p | p.Prime ∧ P p}.Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  have h0 : PrimeDensity (fun _ => False) 1 := by
    apply density_one_mono h
    filter_upwards [eventually_gt_atTop N] with p hp hpr hpp
    exact hp.not_ge (hN (show p ∈ {q | q.Prime ∧ P q} from ⟨hpr,hpp⟩))
  exact one_ne_zero (tendsto_nhds_unique h0 density_empty)

/-! ## The two analytic inputs -/

/-- Data of the reductions of a fixed curve. Only the ordinary primes
need an order and a Frobenius element with the prescribed trace and norm.
Values of the last two functions elsewhere can be chosen arbitrarily. -/
structure Reductions where
  good : ℕ → Prop
  a : ℕ → ℤ
  order : ℕ → ImaginaryOrder
  frob : ∀ p, (order p).R
  compare : ∀ p, p.Prime → good p → ¬ (p : ℤ) ∣ a p →
    trace (frob p) = a p ∧ norm (frob p) = p

namespace Reductions
variable (R : Reductions)

def Ordinary (p : ℕ) := p.Prime ∧ R.good p ∧ ¬ (p : ℤ) ∣ R.a p

def Δ (p : ℕ) : ℝ := (R.order p).disc.natAbs

def gap (p : ℕ) : ℝ := 4 * (p : ℝ) - (R.a p : ℝ)^2

def absTrace (p : ℕ) : ℝ := |(R.a p : ℝ)| / (2 * Real.sqrt p)

/-- In the basis 1,ω the index [O : ℤ[Frob]] is the absolute value
of the second coordinate. This is the exceptional set in the GRH input. -/
def LargeIndex (η : ℝ) (p : ℕ) :=
  R.Ordinary p ∧ (p : ℝ)^η < ((R.frob p).im : ℝ)^2

/-- Cojocaru–Fitzpatrick under division-field GRH, in index form. -/
def GRHIndexBound : Prop :=
  ∀ η : ℝ, 0 < η → PrimeDensity (R.LargeIndex η) 0

def band (l u : ℝ) (p : ℕ) := R.good p ∧ l ≤ R.absTrace p ∧ R.absTrace p ≤ u

end Reductions

/-- CDF of the absolute value of a semicircle-distributed trace on [-1,1],
on the interval [0,1]. Its density there is 4 √(1-x²) / π. -/
def stMass (x : ℝ) : ℝ :=
  2 * (Real.arcsin x + x * Real.sqrt (1-x^2)) / Real.pi

/-- Fixed intervals only. In particular there is no moving endpoint or
density assertion about ordinary primes in this hypothesis. -/
def SatoTate (R : Reductions) : Prop :=
  ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
    PrimeDensity (R.band l u) (stMass u - stMass l)

theorem interior_mass {b : ℝ} (hb : b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ b < stMass (1-δ) - stMass δ := by
  have hc : Continuous stMass := by
    unfold stMass
    fun_prop
  have h : Tendsto (fun δ : ℝ => stMass (1-δ) - stMass δ) (𝓝[>] 0) (𝓝 1) := by
    have he : stMass (1-0) - stMass 0 = 1 := by
      simp [stMass, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    have hf : Continuous (fun δ : ℝ => stMass (1-δ) - stMass δ) := by fun_prop
    have ht := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [he] at ht
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  exact (hpos.and (hsmall.and (h.eventually_const_lt hb))).exists

variable {R : Reductions} {p m r : ℕ} {ε η : ℝ}

/-- The index identity comes from trace and norm. In particular the
characteristic is prime to the order discriminant and the index is nonzero. -/
theorem frobenius_discriminant (h : R.Ordinary p) :
    (R.order p).disc ∣ R.a p ^ 2 - 4 * (p : ℤ) ∧
    ¬ (p : ℤ) ∣ (R.order p).disc ∧
    (R.frob p).im ≠ 0 ∧
    R.gap p = ((R.frob p).im : ℝ)^2 * R.Δ p ∧ R.Δ p ≤ 4 * (p : ℝ) := by
  obtain ⟨ht,hn⟩ := R.compare p h.1 h.2.1 h.2.2
  have he := trace_norm_discriminant (R.frob p)
  rw [ht,hn] at he
  have hd : (R.order p).disc ∣ R.a p ^ 2 - 4 * (p : ℤ) := by
    rw [he]; exact dvd_mul_left _ _
  have hi : (R.frob p).im ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    apply ord_frobenius_disc h.1 h.2.2
    rw [sub_eq_zero.mp he, sub_self]
    exact dvd_zero _
  have hg : R.gap p = ((R.frob p).im : ℝ)^2 * R.Δ p := by
    have hd' : ((R.order p).disc.natAbs : ℤ) = -(R.order p).disc := by
      rw [Int.natCast_natAbs, abs_of_neg (show (R.order p).disc < 0 from (R.order p).negative)]
    unfold Reductions.gap Reductions.Δ
    have hz : 4 * (p : ℤ) - R.a p ^ 2 =
        (R.frob p).im ^ 2 * ((R.order p).disc.natAbs : ℤ) := by
      rw [hd', mul_neg, ← he]; ring
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hz
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hr
    exact hr
  have hsq : (1 : ℝ) ≤ ((R.frob p).im : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ (R.frob p).im^2 by
      have := sq_pos_of_ne_zero hi
      omega)
  refine ⟨hd, ord_elliptic_disc_coprime_p h.1 hd h.2.2, hi, hg, ?_⟩
  calc
    _ ≤ ((R.frob p).im : ℝ)^2 * R.Δ p :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hsq
    _ = R.gap p := hg.symm
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

/-- Staying away from zero and the endpoints rules out supersingular
traces and leaves a fixed fraction of p in the Frobenius discriminant. -/
theorem band_estimate {δ : ℝ} (hδ : 0 < δ) (hp : p.Prime) (h5 : 5 ≤ p)
    (h : R.band δ (1-δ) p) : R.Ordinary p ∧ δ * (p : ℝ) ≤ R.gap p := by
  have hp4 : 4 < (p : ℝ) := by exact_mod_cast (show 4 < p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hs : 0 < 2 * Real.sqrt p := by positivity
  have ht := hδ.trans_le h.2.1
  have hne : R.a p ≠ 0 := by
    intro he
    simp [Reductions.absTrace, he] at ht
  have hu := (div_le_iff₀ hs).mp h.2.2
  have h1 : 0 ≤ 1-δ := (ht.trans_le h.2.2).le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hp0.le] at hsq
  have hgap : δ * (p : ℝ) ≤ R.gap p := by
    unfold Reductions.gap
    nlinarith only [hsq, mul_nonneg (mul_nonneg hδ.le h1) hp0.le, mul_pos hδ hp0]
  refine ⟨⟨hp,h.1,?_⟩,hgap⟩
  intro hdiv
  have hl : (p : ℝ) ≤ |(R.a p : ℝ)| := by
    have hd : (p : ℤ) ∣ |R.a p| := by
      rcases abs_choice (R.a p) with hh | hh
      · rwa [hh]
      · rw [hh]; exact dvd_neg.mpr hdiv
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) hd
  have hb := pow_le_pow_left₀ hp0.le hl 2
  rw [sq_abs] at hb
  unfold Reductions.gap at hgap
  nlinarith only [hb,hgap,mul_pos hδ hp0,mul_lt_mul_of_pos_right hp4 hp0]

theorem eventually_power (hη : 0 < η) (C : ℝ) :
    ∀ᶠ p : ℕ in atTop, C ≤ (p : ℝ)^η :=
  ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop C)

/-- Sato–Tate alone removes supersingular primes and the moving pair
of endpoint regions, even after discarding any density-zero set E. -/
theorem sato_tate_gap (hST : SatoTate R) (hη : 0 < η)
    {E : ℕ → Prop} (hE : PrimeDensity E 0) :
    PrimeDensity (fun p => R.Ordinary p ∧ (p : ℝ)^(1-η) ≤ R.gap p ∧ ¬ E p) 1 := by
  apply density_one_of_tests hE
  intro b hb
  obtain ⟨δ,hδ,hhalf,hm⟩ := interior_mass hb
  refine ⟨R.band δ (1-δ), _, hm, hST δ (1-δ) hδ.le (by linarith) (by linarith), ?_⟩
  filter_upwards [eventually_ge_atTop 5, eventually_power hη (1/δ)] with p hp hpow hpr h hE
  obtain ⟨ho,hg⟩ := band_estimate hδ hpr hp h
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  refine ⟨ho, le_trans ?_ hg, hE⟩
  rw [Real.rpow_sub hp0, Real.rpow_one, div_le_iff₀ (by positivity)]
  have he := (div_le_iff₀ hδ).mp hpow
  nlinarith only [mul_le_mul_of_nonneg_right he hp0.le]

/-- On an ordinary fibre the index comparison is equivalent to the
Cojocaru–Fitzpatrick inequality in the form printed in §7. -/
theorem index_bound_iff (ho : R.Ordinary p) (η : ℝ) :
    ((R.frob p).im : ℝ)^2 ≤ (p : ℝ)^η ↔ R.gap p / (p : ℝ)^η ≤ R.Δ p := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast ho.1.pos
  have hd : 0 < R.Δ p := by
    unfold Reductions.Δ
    exact_mod_cast Int.natAbs_pos.mpr (show (R.order p).disc ≠ 0 from
      (show (R.order p).disc < 0 from (R.order p).negative).ne)
  obtain ⟨_,_,_,he,_⟩ := frobenius_discriminant ho
  rw [he, div_le_iff₀ (by positivity), mul_comm (R.Δ p)]
  exact ⟨fun h => mul_le_mul_of_nonneg_right h hd.le, fun h => le_of_mul_le_mul_right h hd⟩

/-- The two half-errors in the paper. The second inequality is the
index version of the cited lower bound after removing the exceptional set. -/
def Typical (R : Reductions) (η : ℝ) (p : ℕ) : Prop :=
  R.Ordinary p ∧ (p : ℝ)^(1-η) ≤ R.gap p ∧ ((R.frob p).im : ℝ)^2 ≤ (p : ℝ)^η

theorem typical_density (hGRH : R.GRHIndexBound) (hST : SatoTate R)
    (hη : 0 < η) : PrimeDensity (Typical R η) 1 := by
  apply density_one_mono (sato_tate_gap hST hη (hGRH η hη))
  refine Eventually.of_forall fun p _ h => ⟨h.1,h.2.1,?_⟩
  exact le_of_not_gt fun hh => h.2.2 ⟨h.1,hh⟩

def DiscriminantAt (R : Reductions) (ε : ℝ) (p : ℕ) : Prop :=
  R.Ordinary p ∧ ¬ (p : ℤ) ∣ (R.order p).disc ∧
    (p : ℝ)^(1-ε) ≤ R.Δ p ∧ R.Δ p ≤ 4 * (p : ℝ)

theorem discriminant_of_typical (h : Typical R (ε/2) p) : DiscriminantAt R ε p := by
  obtain ⟨_,hcop,_,_,hu⟩ := frobenius_discriminant h.1
  have hp : 0 < (p : ℝ) := by exact_mod_cast h.1.1.pos
  refine ⟨h.1,hcop,?_,hu⟩
  calc
    _ = (p : ℝ)^(1-ε/2) / (p : ℝ)^(ε/2) := by
      rw [← Real.rpow_sub hp, show 1-ε/2-ε/2 = 1-ε by ring]
    _ ≤ R.gap p / (p : ℝ)^(ε/2) := div_le_div_of_nonneg_right h.2.1 (by positivity)
    _ ≤ R.Δ p := (index_bound_iff h.1 _).mp h.2.2

/-- Conditional arithmetic conclusion for the fixed curve. The only
analytic assumptions are the GRH index estimate and fixed-interval
Sato–Tate. In particular both exceptional trace regions have been removed. -/
theorem grh_sato_tate_interface (hGRH : R.GRHIndexBound) (hST : SatoTate R)
    (hε : 0 < ε) :
    PrimeDensity (DiscriminantAt R ε) 1 ∧
    {p | p.Prime ∧ DiscriminantAt R ε p}.Infinite := by
  have hd : PrimeDensity (DiscriminantAt R ε) 1 := density_one_mono
    (typical_density hGRH hST (half_pos hε))
    (Eventually.of_forall fun _ _ h => discriminant_of_typical h)
  exact ⟨hd,infinite_of_density_one hd⟩

/-! ## Minimum among individual effective classes -/

section Cycles
variable {K : Type*} [Field K] [CharZero K] {O : ImaginaryOrder}
  {E : Cycles K m r} {j : Fin (r+1)}

/-- The two geometric comparisons on an ordinary fibre. E d X records
an effective integral cycle of degree d with split class X. Only the raw
products (including their axes) need to be realized. No upper or lower
bound, spanning assertion, or existence of a minimum is part of the input. -/
structure CycleRealization (O : ImaginaryOrder) (p : ℕ) (E : Cycles K m r) : Prop where
  products : ∃ D : Splitting O K, ∀ d X, productCycles D m r d X → E d X
  extract : ∀ d X, E d X → HasExtractions O p d X

omit [CharZero K] in
/-- Specialize the surface and external-product interfaces of ET_G1 to
the image of an actual cycle class map in split coordinates. -/
theorem realization_of_cycle_map {ι H k : Type*} [Field k] [Algebra k K]
    [AddCommGroup H] [Module k H] {Z : ι → H2 O} (S : Surface Z) (D : Splitting O K)
    (a : H →ₗ[k] ExteriorZero K m r) (A : ℕ → H → Prop)
    (hA : ExternalProducts Z D a A)
    (hx : ∀ d y, A d y → HasExtractions O p d (a y)) :
    CycleRealization O p (fun d X => ∃ y, A d y ∧ a y = X) := by
  constructor
  · refine ⟨D, ?_⟩
    rintro _ _ ⟨B,n,x,hx,rfl,rfl⟩
    exact hA B n x (effective_product S hx)
  · rintro d _ ⟨y,hy,rfl⟩
    exact hx d y hy

/-- The alternating-pair generators from characteristic zero span
exactly the invariant layer in split coordinates. -/
theorem invariant_specialization (K : Type*) [Field K] [CharZero K] (m r : ℕ) :
    Submodule.span K (generators m r 0 (1 : K)) = Vle K m r 0 := by
  ext X
  rw [invariant_span_global, invariant_iff_Vzero]
  constructor
  · rintro ⟨y,rfl⟩
    exact (mem_Vle_iff _ _).mpr fun k hk => pure_component y k hk.ne
  · rintro ⟨z,rfl⟩
    refine ⟨z 0, ?_⟩
    change vector (z 0) = ∑ i, vector (z i)
    rw [Fin.sum_univ_one]

/-- An admissible block with exactly 2j degree-one slots. -/
theorem block_exists (hj : j.val ≤ min r (m-r)) (hrm : r ≤ m) :
    ∃ B : Block m r, j.val = B.half := by
  obtain ⟨s,hs,cs⟩ := exists_subset_card_eq
    (show 2*j.val ≤ (univ : Finset (Fin m)).card by simp; omega)
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq
    (show r-j.val ≤ (univ \ s).card by
      rw [card_sdiff_of_subset hs, card_univ, Fintype.card_fin, cs]
      omega)
  have hd : Disjoint s t := disjoint_left.mpr fun _ hi hk => (mem_sdiff.mp (ht hk)).2 hi
  let B : Block m r := ⟨(s,t),hd,by dsimp; omega⟩
  exact ⟨B, by change j.val = s.card / 2; omega⟩

def layerDegrees (E : Cycles K m r) (j : Fin (r+1)) : Set ℕ :=
  {d | ∃ X, E d X ∧ (decomposition K m r).symm X j ≠ 0}

/-- Extract an *individual* product with nonzero j-component from the
pure vector in the span. The averaging used to produce that vector need
not preserve effectivity. -/
theorem product_reaches_layer (D : Splitting O K) (hrm : r ≤ m)
    (hj : j.val ≤ min r (m-r)) :
    ∃ d ∈ layerDegrees (productCycles D m r) j, (d : ℝ) ≤ cutoff O m r j.val := by
  obtain ⟨B,hB⟩ := block_exists hj hrm
  obtain ⟨f,x,hf,_,_,_,hc,hx⟩ := pure_product D B hB.le
  have hn : (decomposition K m r).symm (vector x) j ≠ 0 := by
    apply (component_detected_iff _ _).mpr
    refine ⟨B,hB.le,f,hf,?_⟩
    rw [hc]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (mixed_nonzero D))
  by_contra h
  apply hn
  generalize vector x = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨d,hd,hX⟩ := hX
    exact Classical.byContradiction fun hne => h ⟨d,⟨X,hX,hne⟩,hd⟩
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add, Pi.add_apply, hX, hY, add_zero]
  | smul a X _ hX => rw [map_smul, Pi.smul_apply, hX, smul_zero]

/-- The two absolute constants in the fibrewise estimate, for the true
minimum. The lower bound uses the cutoff immediately below layer j. -/
theorem least_degree_bounds (ho : R.Ordinary p)
    (G : CycleRealization (R.order p) p E) (hrm : r ≤ m)
    (hj0 : 0 < j.val) (hj : j.val ≤ min r (m-r)) :
    ∃ d : ℕ, IsLeast (layerDegrees E j) d ∧
      R.Δ p ^ ((j.val : ℝ)/2) < (scale r : ℝ) * d ∧
      (d : ℝ) ≤ upperConstant m r * R.Δ p ^ ((j.val : ℝ)/2) := by
  obtain ⟨D,hD⟩ := G.products
  obtain ⟨d,⟨X,hX,hjX⟩,hd⟩ := product_reaches_layer D hrm hj
  have hx : d ∈ layerDegrees E j := ⟨X,hD d X hX,hjX⟩
  have hex : ∃ n, n ∈ layerDegrees E j := ⟨d,hx⟩
  let n := Nat.find hex
  have hmin : IsLeast (layerDegrees E j) n := ⟨Nat.find_spec hex,fun _ hk => Nat.find_min' hex hk⟩
  refine ⟨n,hmin,?_,(Nat.cast_le.mpr (hmin.2 hx)).trans hd⟩
  obtain ⟨Y,hY,hn⟩ := hmin.1
  have hdiv : (R.order p).disc ∣ R.a p^2 - 4 * (p : ℤ)^1 := by
    rw [pow_one]; exact (frobenius_discriminant ho).1
  have he : j.val - 1 + 1 = j.val := by omega
  have hlt : (R.order p).disc.natAbs ^ j.val < (scale r * n)^2 := by
    by_contra! hle
    have hmem := cutoff_mem (j := j.val-1) ho.1 (by decide : 0 < 1) hdiv ho.2.2
      (G.extract n Y hY) (by rwa [he])
    exact hn ((mem_Vle_iff _ _).mp hmem j (by omega))
  have hr : R.Δ p ^ ((j.val : ℝ)/2) = Real.sqrt (R.Δ p ^ j.val) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (show 0 ≤ R.Δ p from Nat.cast_nonneg _)]
    congr 1
    ring
  rw [hr, Real.sqrt_lt (by unfold Reductions.Δ; positivity) (by positivity)]
  unfold Reductions.Δ
  exact_mod_cast hlt

end Cycles

/-! ## Absorbing the constants simultaneously for all layers -/

/-- At the smaller error η = ε/(r+1), the loss η j / 2 is at most
ε/2. The remaining ε/2 absorbs the full lower-bound constant. -/
theorem absorb_lower {x D L A t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t)
    (hloss : η * t ≤ ε/2) (hD : x^(1-η) ≤ D)
    (hA : 0 < A) (hsmall : A ≤ x^(ε/2)) (hL : D^t < A * L) :
    x^(t-ε) ≤ L := by
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ hA
  calc
    _ ≤ x^(ε/2) * x^(t-ε) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = x^(ε/2+(t-ε)) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x^((1-η)*t) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = (x^(1-η))^t := Real.rpow_mul hx0.le _ _
    _ ≤ D^t := Real.rpow_le_rpow (by positivity) hD ht
    _ ≤ _ := hL.le

theorem absorb_upper {x D L C t u : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (htu : t ≤ u)
    (hD0 : 0 ≤ D) (hD : D ≤ 4*x) (hC : 0 < C) (hsmall : C * (4 : ℝ)^u ≤ x^ε)
    (hL : L ≤ C * D^t) : L ≤ x^(t+ε) := by
  calc
    L ≤ C * D^t := hL
    _ ≤ C * (4*x)^t := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD0 hD ht) hC.le
    _ = C * 4^t * x^t := by rw [Real.mul_rpow (by norm_num) hx.le, mul_assoc]
    _ ≤ x^ε * x^t := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) htu) hC.le).trans hsmall
    _ = x^(t+ε) := by rw [Real.rpow_add hx, mul_comm]

variable {K : Type*} [Field K] [CharZero K]

/-- All positive layers are tested on the same set of good ordinary
primes. The minimum ranges over integral degrees before any span. -/
def SectionSeven (R : Reductions) (E : ℕ → Cycles K m r) (ε : ℝ) (p : ℕ) : Prop :=
  DiscriminantAt R ε p ∧
  ∀ j : Fin (r+1), 1 ≤ j.val → j.val ≤ min r (m-r) →
    ∃ d : ℕ, IsLeast (layerDegrees (E p) j) d ∧
      (p : ℝ)^((j.val : ℝ)/2-ε) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (p : ℝ)^((j.val : ℝ)/2+ε)

/-- Conditional prime-density corollary of §7. The arithmetic hypotheses
refer only to the fixed curve, and the cycle comparison is fibrewise.
The density is exactly one relative to all primes. -/
theorem section_7_prime_density_corollary
    (hGRH : R.GRHIndexBound) (hST : SatoTate R)
    (hr : 0 < r) (hrm : r < m) (E : ℕ → Cycles K m r)
    (G : ∀ p, R.Ordinary p → CycleRealization (R.order p) p (E p))
    (hε : 0 < ε) :
    PrimeDensity (SectionSeven R E ε) 1 ∧
    {p | p.Prime ∧ SectionSeven R E ε p}.Infinite := by
  let η := ε / ((r : ℝ)+1)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hη : 0 < η := by unfold η; positivity
  have heq : η * ((r : ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hle : η ≤ ε := by nlinarith
  have hd : PrimeDensity (SectionSeven R E ε) 1 := by
    apply density_one_mono (grh_sato_tate_interface hGRH hST hη).1
    filter_upwards [eventually_power (half_pos hε) (scale r),
      eventually_power hε (upperConstant m r * (4 : ℝ)^((r : ℝ)/2))] with p hA hC hp h
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    obtain ⟨ho,hcop,hlo,hhi⟩ := h
    refine ⟨⟨ho,hcop,?_,hhi⟩,?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : 1-ε ≤ 1-η)).trans hlo
    intro j hj0 hj
    obtain ⟨d,hmin,hl,hu⟩ := least_degree_bounds ho (G p ho) hrm.le hj0 hj
    have hjr : (j.val : ℝ) ≤ r := by exact_mod_cast (le_min_iff.mp hj).1
    have hj' : 0 ≤ (j.val : ℝ)/2 := by positivity
    have hloss : η * ((j.val : ℝ)/2) ≤ ε/2 := by
      nlinarith only [heq, hη, mul_le_mul_of_nonneg_left hjr hη.le]
    have hs : 0 < (scale r : ℝ) := by unfold scale; positivity
    exact ⟨d,hmin,absorb_lower hp1 hj' hloss hlo hs hA hl,
      absorb_upper (by linarith : 0 < (p : ℝ)) hj' (by linarith : (j.val : ℝ)/2 ≤ (r : ℝ)/2)
        (Nat.cast_nonneg _) hhi (upperConstant_pos m r) hC hu⟩
  exact ⟨hd,infinite_of_density_one hd⟩

/-- Even after imposing an arbitrary fixed lower bound on the
discriminant and on every positive-layer minimum the density is one.
This also gives infinitely many such primes for every bound. -/
theorem arbitrarily_large_thresholds
    (hGRH : R.GRHIndexBound) (hST : SatoTate R)
    (hr : 0 < r) (hrm : r < m) (E : ℕ → Cycles K m r)
    (G : ∀ p, R.Ordinary p → CycleRealization (R.order p) p (E p))
    (hε : 0 < ε) (B : ℝ) :
    let P := fun p => SectionSeven R E ε p ∧ B ≤ R.Δ p ∧
      ∀ j : Fin (r+1), 1 ≤ j.val → j.val ≤ min r (m-r) →
        ∀ d ∈ layerDegrees (E p) j, B ≤ (d : ℝ)
    PrimeDensity P 1 ∧ {p | p.Prime ∧ P p}.Infinite := by
  intro P
  let e := min ε (1/4)
  have he : 0 < e := lt_min hε (by norm_num)
  have he₁ : e ≤ ε := min_le_left _ _
  have he₂ : e ≤ 1/4 := min_le_right _ _
  have hd : PrimeDensity P 1 := by
    apply density_one_mono (section_7_prime_density_corollary hGRH hST hr hrm E G he).1
    filter_upwards [eventually_power (by norm_num : (0 : ℝ) < 1/4) B] with p hb hp h
    have hmono := fun {a b : ℝ} (hab : a ≤ b) =>
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (p : ℝ) by exact_mod_cast hp.one_le) hab
    obtain ⟨⟨ho,hcop,hlo,hhi⟩,hdeg⟩ := h
    refine ⟨⟨⟨ho,hcop,(hmono (by linarith : 1-ε ≤ 1-e)).trans hlo,hhi⟩,?_⟩,
      hb.trans ((hmono (by linarith : 1/4 ≤ 1-e)).trans hlo),?_⟩
    · intro j hj hj'
      obtain ⟨d,hd,hl,hu⟩ := hdeg j hj hj'
      exact ⟨d,hd,(hmono (by linarith)).trans hl,hu.trans (hmono (by linarith))⟩
    · intro j hj hj' n hn
      obtain ⟨d,hd,hl,_⟩ := hdeg j hj hj'
      have hj1 : 1 ≤ (j.val : ℝ) := by exact_mod_cast hj
      exact hb.trans ((hmono (by linarith : 1/4 ≤ (j.val : ℝ)/2-e)).trans
        (hl.trans (Nat.cast_le.mpr (hd.2 hn))))
  exact ⟨hd,infinite_of_density_one hd⟩

/-! ## A concrete check on the square -/

open ET_A1

/-- The square in the nef Hermitian lattice of ET_A1, with its full
split divisor class from ET_G1. -/
def squareClasses {O : ImaginaryOrder} (D : Splitting O K) : Cycles K 2 1 :=
  fun d X => ∃ M : H2 O, 0 ≤ inter O M M ∧ degH M = (d : ℤ) ∧
    X = divisorFactor D M 0 1 univ false

/-- On the square the j = 1 detector is precisely the imaginary
coordinate of the off-diagonal entry, times a nonzero scalar. -/
theorem square_detector {O : ImaginaryOrder} (D : Splitting O K) (M : H2 O) :
    (decomposition K 2 1).symm (divisorFactor D M 0 1 univ false) 1 ≠ 0 ↔
      M.2.2.im ≠ 0 := by
  let X : ExteriorZero K 2 1 := divisorFactor D M 0 1 univ false
  have hα : D.α - D.β ≠ 0 := by
    simpa [left, right, witness, balanced, generator_im] using mixed_nonzero D
  have hq : coefficient (X (full 1)) (fun _ => 1) =
      shuffle K (0 : Fin 2) 1 univ * ((M.2.2.im : K) * (D.α-D.β)) := by
    have hf : (full 1).odd.powersetCard (full 1).half = {{0},{1}} := by decide +kernel
    have h₀ : ({0} : Sites 2) ∈ (full 1).odd.powersetCard (full 1).half := by decide +kernel
    have h₁ : ({1} : Sites 2) ∈ (full 1).odd.powersetCard (full 1).half := by decide +kernel
    rw [coefficient_eq, hf, sum_pair (by decide : ({0} : Sites 2) ≠ {1})]
    simp only [extend, dite_eq_left h₀, dite_eq_left h₁, mul_one]
    simp [X, divisorFactor, full, Block.odd, mixed, xy, left, right]
    ring
  have htest : coefficient (X (full 1)) (fun _ => 1) ≠ 0 ↔ M.2.2.im ≠ 0 := by
    have hs : shuffle K (0 : Fin 2) 1 univ ≠ 0 := by simp [shuffle]
    rw [hq, mul_ne_zero_iff, mul_ne_zero_iff]
    simp [hs,hα]
  rw [component_detected_iff, ← htest]
  constructor
  · rintro ⟨B,hb,f,hf,hc⟩
    change 1 ≤ B.half at hb
    have hs := B.size
    have hd := B.degree
    have he : B = full 1 := by
      apply Block.ext
      · change B.odd = univ
        apply eq_univ_of_card
        rw [Fintype.card_fin]
        omega
      · change B.pts = ∅
        exact card_eq_zero.mp (by omega)
    subst B
    change Diagram _ ((full 1).half - 1) _ at hf
    rw [full_half, Nat.sub_self] at hf
    cases hf
    exact hc
  · intro h
    refine ⟨full 1, (full_half 1).ge, fun _ => 1, ?_, h⟩
    change Diagram _ ((full 1).half - 1) _
    rw [full_half, Nat.sub_self]
    exact .sym _

theorem square_minimum {O : ImaginaryOrder} (D : Splitting O K) :
    IsLeast (layerDegrees (squareClasses D) 1) (threshold O.disc.natAbs) := by
  have he : layerDegrees (squareClasses D) 1 =
      {l : ℕ | ∃ M ∈ newClasses O, degH M = (l : ℤ)} := by
    ext d
    constructor
    · rintro ⟨_,⟨M,hM,hd,rfl⟩,hn⟩
      have hpos : 0 ≤ degH M := hd.symm ▸ Int.natCast_nonneg d
      exact ⟨M,⟨(square_detector D M).mp hn,(nef_boundary_iff M).mpr ⟨hM,hpos⟩⟩,hd⟩
    · rintro ⟨M,hM,hd⟩
      exact ⟨_,⟨M,((nef_boundary_iff M).mp hM.2).1,hd,rfl⟩,(square_detector D M).mpr hM.1⟩
  rw [he]
  exact lattice_min_nat O

/-- The first row of the paper, m = 2, r = j = 1 and ε = 1/4.
Here the Frobenius index is one. We check the intermediate gap and index
bounds, both discriminant bounds, both fibre constants and the two
prime powers at the actual lattice minimum. This finite check uses
neither distribution hypothesis. -/
theorem section_7_numeric_check :
    Nat.Prime 29 ∧ traceAt 29 = -7 ∧ ¬ (29 : ℤ) ∣ (-7) ∧
    (∃ (O : ImaginaryOrder) (φ : O.R) (D : Splitting O ℂ),
      norm φ = 29 ∧ trace φ = -7 ∧ φ.im.natAbs = 1 ∧
      O.disc = -67 ∧ ¬ (29 : ℤ) ∣ O.disc ∧
      IsLeast (layerDegrees (squareClasses D) 1) 9) ∧
    4 * (29 : ℝ) - (-7)^2 = 67 ∧
    (29 : ℝ)^(1-(1/4 : ℝ)/2) ≤ 67 ∧ (1 : ℝ)^2 ≤ (29 : ℝ)^((1/4 : ℝ)/2) ∧
    (29 : ℝ)^(1-1/4 : ℝ) ≤ 67 ∧ (67 : ℝ) ≤ 4*29 ∧
    scale 1 = 82 ∧ upperConstant 2 1 = 2 ∧
    (67 : ℝ)^(1/2 : ℝ) < (scale 1 : ℝ) * 9 ∧
    (9 : ℝ) ≤ upperConstant 2 1 * (67 : ℝ)^(1/2 : ℝ) ∧
    (29 : ℝ)^(1/2-1/4 : ℝ) ≤ 9 ∧ (9 : ℝ) ≤ (29 : ℝ)^(1/2+1/4 : ℝ) := by
  obtain ⟨hp,ht,ha,_,_,hb,⟨O,φ,hn,hφ⟩,hall⟩ := section_1_table.2.1
  obtain ⟨hi,hdisc,_⟩ := hall O φ hn hφ
  obtain ⟨D⟩ := splitting_exists O ℂ
  have hm := square_minimum D
  have hd : threshold O.disc.natAbs = 9 := by simpa [hdisc] using hb
  rw [hd] at hm
  have hscale : scale 1 = 82 := by norm_num [scale, sum_range_succ, Nat.choose]
  have hupper : upperConstant 2 1 = 2 := by norm_num [upperConstant]
  have hpow {t : ℝ} (h : t ≤ 1) : (29 : ℝ)^t ≤ 67 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 29) h).trans
      (by rw [Real.rpow_one]; norm_num)
  refine ⟨hp,ht,ha,⟨O,φ,D,hn,hφ,hi,hdisc,by rw [hdisc]; decide,hm⟩,
    by norm_num,hpow (by norm_num),?_,hpow (by norm_num),by norm_num,
    hscale,hupper,?_,?_,?_,?_⟩
  · rw [one_pow]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · rw [hscale, ← Real.sqrt_eq_rpow, Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [hupper, ← Real.sqrt_eq_rpow, ← sq_le_sq₀ (by norm_num) (by positivity),
      mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 29)]
    norm_num
  · rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 4 ≠ 0),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 29),
      show (1/2+1/4 : ℝ)*(↑(4 : ℕ)) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num

end Proofs.EllipticThresholds.ET_A4
