import Proofs.EllipticThresholds.ET_A3_QuadraticForms
import Proofs.EllipticThresholds.ET_G1_SurfaceAndUpperBound

/-!
# Paper G, §§5–7. Fibre cuts, the difference map and the two thresholds

We use split exterior coordinates and integral numerical intersection rings.
The geometric interfaces below concern *individual* operations on cycles:
proper general fibres and the projection formula, the theorem of the square,
positivity on products of nef classes, and comparison of cycle classes.
They do not require a degree inequality, extraction, filtration or rank formula.
-/

noncomputable section
namespace Proofs.EllipticThresholds.ET_G2

open Finset Module Proofs.Shared.SH_G4
open Proofs.EllipticThresholds.ET_A2 Proofs.EllipticThresholds.ET_A3
open Proofs.EllipticThresholds.ET_G1

variable {K : Type*} [Field K] {O : ImaginaryOrder} {m r j t p D : ℕ}

/-! ## A diagram as an actual sequence of disjoint diagonal cuts -/

inductive Pattern : Sites m → ℕ → (Sites m → K) → Type _ where
  | free (s : Sites m) : Pattern s 0 (fun _ => 1)
  | cut {s : Sites m} {i k : Fin m} {t : ℕ} {d : Sites m → K}
      (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k)
      (rest : Pattern ((s.erase i).erase k) t d) : Pattern s (t+1) (pair i k d)

namespace Pattern
variable {s : Sites m} {d : Sites m → K}

theorem of_diagram (h : Diagram s t d) : Nonempty (Pattern s t d) := by
  induction h with
  | sym s => exact ⟨.free s⟩
  | alt hi hk hne _ ih => exact ⟨.cut hi hk hne ih.some⟩

theorem diagram (q : Pattern s t d) : Diagram s t d := by
  induction q with
  | free s => exact .sym s
  | cut hi hk hne _ ih => exact .alt hi hk hne ih

def keep {s : Sites m} {t : ℕ} {d : Sites m → K} (q : Pattern s t d) : Sites m :=
  match q with
  | .free u => u
  | .cut _ _ _ z => keep z

def edges {s : Sites m} {t : ℕ} {d : Sites m → K} (q : Pattern s t d) :
    List (Fin m × Fin m) :=
  match q with
  | .free _ => []
  | @cut _ _ _ _ i k _ _ _ _ _ z => (i,k) :: edges z

theorem sizes (q : Pattern s t d) :
    q.keep ⊆ s ∧ q.keep.card + 2*t = s.card ∧ q.edges.length = t ∧
    ∀ e ∈ q.edges, e.1 ≠ e.2 := by
  induction q with
  | free => simp [keep, edges]
  | @cut s i k t d hi hk hne q ih =>
    obtain ⟨hs,hc,hl,he⟩ := ih
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hk⟩), card_erase_of_mem hi] at hc
    have := card_pos.mpr ⟨k, mem_erase.mpr ⟨hne.symm,hk⟩⟩
    rw [card_erase_of_mem hi] at this
    refine ⟨hs.trans ((erase_subset _ _).trans (erase_subset _ _)), ?_, ?_, ?_⟩
    · rw [keep]; omega
    · simp [edges, hl]
    · simpa [edges, hne] using he

/-- Enumerate precisely the inverted slots. -/
def slots (q : Pattern s t d) : Fin (2*t) ≃ ↥(s \ q.keep) :=
  (s \ q.keep).orderIsoOfFin (by
    rw [card_sdiff_of_subset q.sizes.1]
    have := q.sizes.2.1
    omega) |>.toEquiv

/-- Integrate successive translated diagonals, then multiply the free slots. -/
def integrate (j : ℕ) {s : Sites m} {t : ℕ} {d : Sites m → K} (q : Pattern s t d)
    (x : Sites m → K) : K :=
  match q with
  | .free u => ∑ A ∈ u.powersetCard j, x A
  | @cut _ _ _ _ i k _ _ _ _ _ z => integrate j z (contract i k x)

theorem integration (q : Pattern s t d) (x : Sites m → K) (j : ℕ) :
    q.integrate j x = ∑ A ∈ s.powersetCard (j+t), x A * d A := by
  induction q generalizing x with
  | free => simp [integrate]
  | cut hi hk hne q ih =>
    rw [integrate, ← Nat.add_assoc, alternating_pair_duality hi hk hne q.diagram, ih]

end Pattern

/-! ## Nef comparison in a numerical ring

The subsemiring consists of sums of products of nef divisors, including
nonnegative constants. Degree means the degree of the top component
after intersecting with a fixed effective cycle.
-/

section Cone
variable {R : Type} [CommRing R] (N : Subsemiring R)

def Below (x y : R) := x ∈ N ∧ y - x ∈ N

theorem below_mul {x y z w : R} (h : Below N x y) (g : Below N z w) :
    Below N (x*z) (y*w) := by
  have hw : w ∈ N := by simpa using N.add_mem g.2 g.1
  exact ⟨N.mul_mem h.1 g.1, by
    rw [show y*w-x*z = (y-x)*w+x*(w-z) by ring]
    exact N.add_mem (N.mul_mem h.2 hw) (N.mul_mem h.1 g.2)⟩

theorem below_pow {x y : R} (h : Below N x y) (n : ℕ) : Below N (x^n) (y^n) := by
  induction n with
  | zero => simp [Below]
  | succ n ih => rw [pow_succ, pow_succ]; exact below_mul N ih h

theorem below_list {α : Type*} (l : List α) (x : α → R) (y : R)
    (h : ∀ i ∈ l, Below N (x i) y) : Below N (l.map x).prod (y^l.length) := by
  induction l with
  | nil => simp [Below]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact below_mul N (h i (by simp)) (ih fun a ha => h a (by simp [ha]))

theorem below_sum (x : Fin m → R) (hx : ∀ i, x i ∈ N) (s : Sites m) :
    Below N (∑ i ∈ s, x i) (∑ i, x i) := by
  refine ⟨N.sum_mem fun i _ => hx i, ?_⟩
  rw [← sum_sdiff_eq_sub (subset_univ s)]
  exact N.sum_mem fun i _ => hx i

end Cone

def emptySites (B : Block m r) := univ \ (B.odd ∪ B.pts)

section Cuts
variable {B : Block m r} {d : Sites m → K}

/-- A single common general fibre, with multiplicities. The degree maps
are taken against the inversions of X. The last formula is push-pull:
a missed fibre and a component of smaller image dimension count as zero. -/
structure FibreCuts (B : Block m r) {d : Sites m → K} (q : Pattern B.odd t d)
    (j D : ℕ) where
  R : Type
  [ring : CommRing R]
  N : Subsemiring R
  e : Fin m → R
  diff : Fin m × Fin m → R
  add : Fin m × Fin m → R
  point : ∀ i, e i ∈ N
  subtraction : ∀ a ∈ q.edges, diff a ∈ N
  addition : ∀ a ∈ q.edges, add a ∈ N
  square : ∀ a ∈ q.edges, add a + diff a = 2 * (e a.1 + e a.2)
  cap : Choices t → R →+ ℤ
  positive : ∀ i x, x ∈ N → 0 ≤ cap i x
  polarized : ∀ i, cap i ((∑ a, e a)^(m-r)) = D
  degree : Choices t → ℕ
  projection : ∀ i, cap i ((∏ a ∈ emptySites B, e a) * (q.edges.map diff).prod *
    (∑ a ∈ q.keep, e a)^j) = degree i

attribute [instance] FibreCuts.ring

namespace FibreCuts
variable {q : Pattern B.odd t d} (F : FibreCuts B q j D)

theorem dimension (ht : j+t = B.half) :
    m-r = (emptySites B).card + t + j ∧ q.keep.card = 2*j := by
  have h : (emptySites B).card + B.half = m-r := (block_sizes B).1
  have hq := q.sizes.2.1
  have := B.size
  omega

theorem bound (ht : j+t = B.half) (i : Choices t) : F.degree i ≤ 2^t * D := by
  let H := ∑ a, F.e a
  have hp (a : Fin m) : Below F.N (F.e a) H := by
    simpa [H] using below_sum F.N F.e F.point {a}
  have hd (a : Fin m × Fin m) (ha : a ∈ q.edges) : Below F.N (F.diff a) (2*H) := by
    have h := below_sum F.N F.e F.point {a.1,a.2}
    rw [sum_pair (q.sizes.2.2.2 a ha)] at h
    refine ⟨F.subtraction a ha, ?_⟩
    have hc := F.N.add_mem (F.addition a ha) (F.N.add_mem h.2 h.2)
    rw [show F.add a = 2 * (F.e a.1 + F.e a.2) - F.diff a from
      eq_sub_of_add_eq (F.square a ha)] at hc
    convert hc using 1
    dsimp [H]
    ring
  have h₀ : Below F.N (∏ a ∈ emptySites B, F.e a) (H^(emptySites B).card) := by
    generalize emptySites B = s
    induction s using Finset.induction_on with
    | empty => simp [Below]
    | @insert a s ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
      exact below_mul F.N (hp a) ih
  have h₁ := below_list F.N q.edges F.diff (2*H) hd
  rw [q.sizes.2.2.1] at h₁
  have h₂ := below_pow F.N (below_sum F.N F.e F.point q.keep) j
  have h := F.positive i _ (below_mul F.N (below_mul F.N h₀ h₁) h₂).2
  rw [map_sub, F.projection, sub_nonneg] at h
  have he : H^(emptySites B).card * (2*H)^t * H^j = (2^t : ℕ) • H^(m-r) := by
    rw [(dimension (q := q) ht).1, pow_add, pow_add, mul_pow, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  change (F.degree i : ℤ) ≤ F.cap i (H^(emptySites B).card * (2*H)^t * H^j) at h
  rw [he, map_nsmul, F.polarized, nsmul_eq_mul] at h
  exact_mod_cast h

theorem variation (ht : j+t = B.half) :
    (∑ i, F.degree i) ≤ 2^(2*t) * 2^t * D := by
  apply (sum_le_sum fun i _ => F.bound ht i).trans
  simp [Choices, mul_assoc]

end FibreCuts
end Cuts

/-! ## The difference map on two effective j-cycles -/

private theorem square_zero_binomial {R : Type} [CommRing R] (x y : R) (hx : x^2 = 0)
    (n : ℕ) : (x+y)^(n+1) = y^(n+1) + (↑(n+1) : R)*x*y^n := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ _ (n+1), ih]
    push_cast
    linear_combination ((n : R)+1)*y^n * hx

/-- The coordinate point divisors square to zero. Compute the factorial
also after pulling them back along the difference map. -/
theorem principal_top {R : Type} [CommRing R] (x : Fin m → R) (hx : ∀ i, x i ^ 2 = 0)
    (s : Sites m) :
    (∑ i ∈ s, x i)^s.card = (s.card.factorial : R) * ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hv : (∑ i ∈ s, x i)^(s.card+1) = 0 := by
      rw [pow_succ, ih, mul_sum]
      apply sum_eq_zero
      intro i hi
      rw [← mul_prod_erase s x hi, mul_assoc, mul_right_comm (x i), ← sq, hx, zero_mul, mul_zero]
    rw [sum_insert ha, card_insert_of_notMem ha, square_zero_binomial _ _ (hx a), hv, ih,
      prod_insert ha, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Each entry records the multiplicity of a component and the degree of
its difference map. Absence of a degree means a nondominating component. -/
def mapDegree (L : List (ℕ × Option ℕ)) : ℕ :=
  (L.map fun a => a.1 * a.2.getD 0).sum

/-- Numerical ring of E^(2j) × E^(2j), tested against U × V.
The four families are pullbacks of individual coordinate point divisors
by addition, subtraction, and the two projections. The fibre over a
general point computes the intersection by translation. -/
structure Difference (j u v : ℕ) where
  R : Type
  [ring : CommRing R]
  N : Subsemiring R
  deg : R →+ ℤ
  positive : ∀ z ∈ N, 0 ≤ deg z
  σ : Fin (2*j) → R
  δ : Fin (2*j) → R
  p₁ : Fin (2*j) → R
  p₂ : Fin (2*j) → R
  addition : ∀ i, σ i ∈ N
  subtraction : ∀ i, δ i ∈ N
  square : ∀ i, σ i + δ i = 2 * (p₁ i + p₂ i)
  point : ∀ i, δ i ^ 2 = 0
  components : List (ℕ × Option ℕ)
  translate : deg (∏ i, δ i) = mapDegree components
  U : ℕ → ℤ
  V' : ℕ → ℤ
  externalProduct : ∀ a b, deg ((∑ i, p₁ i)^a * (∑ i, p₂ i)^b) = U a * V' b
  degU : U j = u
  degV : V' j = v
  dimU : ∀ a, j < a → U a = 0
  dimV : ∀ b, j < b → V' b = 0

attribute [instance] Difference.ring

namespace Difference
variable {u v : ℕ} (G : Difference j u v)

def intersection := mapDegree G.components

def top : TopProducts j u v G.intersection where
  R := G.R
  deg := G.deg
  add := ∑ i, G.σ i
  diff := ∑ i, G.δ i
  left := ∑ i, G.p₁ i
  right := ∑ i, G.p₂ i
  square := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => G.square i
  nef := by
    intro k _
    exact G.positive _ (G.N.mul_mem (G.N.pow_mem (G.N.sum_mem fun i _ => G.addition i) _)
      (G.N.pow_mem (G.N.sum_mem fun i _ => G.subtraction i) _))
  difference := by
    have h := principal_top G.δ G.point univ
    rw [card_univ, Fintype.card_fin] at h
    rw [h, ← nsmul_eq_mul, map_nsmul, G.translate, nsmul_eq_mul]
    rfl
  product := by
    intro k _
    rw [G.externalProduct]
    split
    · subst k
      rw [show 2*j-j = j by omega, G.degU, G.degV]
    · rcases lt_or_gt_of_ne (by assumption : k ≠ j) with h | h
      · rw [G.dimV _ (by omega), mul_zero]
      · rw [G.dimU _ h, zero_mul]

theorem bound : Nonempty (TopProducts j u v G.intersection) ∧
    0 ≤ (G.intersection : ℚ) ∧ (G.intersection : ℚ) ≤ intersectionFactor j * u * v :=
  ⟨⟨G.top⟩, effective_intersection G.top.expand⟩

end Difference

/-! ## The two inversion sums -/

def unitVal (K : Type*) [Field K] (e : ℤˣ) : K := ((e : ℤ) : K)

theorem unitVal_sq (e : ℤˣ) : unitVal K e * unitVal K e = 1 := by
  rw [unitVal, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

def parity (K : Type*) [Field K] (b : Bool) : K := if b then -1 else 1

/-- Action of a coordinate inversion on a Künneth block. -/
def character (K : Type*) [Field K] (ι : Fin (2*t) → Fin m) (s : Sites m) (f : Choices t) :=
  ∏ i, if ι i ∈ s then parity K (f i) else 1

theorem odd_sum (ι : Fin (2*t) → Fin m) (s : Sites m) :
    (∑ f : Choices t, unitVal K (invSign f) * character K ι s f) =
      if ∀ i, ι i ∈ s then (2 : K)^(2*t) else 0 := by
  have h (f : Choices t) : unitVal K (invSign f) = ∏ i, parity K (f i) := by
    rw [unitVal, invSign, Units.val_pow_eq_pow_val, Int.cast_pow]
    simp only [parity, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      ← prod_filter, prod_const]
  simp_rw [h, character, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => parity K b *
    (if ι i ∈ s then parity K b else 1))]
  by_cases he : ∀ i, ι i ∈ s
  · simp [he, parity, one_add_one_eq_two]
  · obtain ⟨i,hi⟩ := not_forall.mp he
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ i) (by simp [parity, hi])

def signed (Y : Choices t → ExteriorZero K (2*j) j) :=
  ∑ f, unitVal K (invSign f) • Y f

theorem quotient_signed (Y : Choices t → ExteriorZero K (2*j) j) :
    quotient (signed Y) = ∑ f, unitVal K (invSign f) * quotient (Y f) := by
  simp only [quotient, signed, coefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, mul_sum]
  exact sum_comm

section FibreClass
variable {B : Block m r} {d : Sites m → K} {q : Pattern B.odd t d}

/-- Comparison for the *unsigned* proper intersection and pushforward
on each block. Point conditions select H⁰, integration selects H² and
the final quotient selects H¹ on retained sites. Other blocks may still
contribute before summing over inversions of the paired coordinates. -/
structure FibreClass (X : ExteriorZero K m r) (B : Block m r)
    {d : Sites m → K} (q : Pattern B.odd t d) (j : ℕ) where
  Y : Choices t → ExteriorZero K (2*j) j
  sign : ℤˣ
  push : (C : Block m r) → Tensor K C.odd C.half →ₗ[K] K
  point : ∀ C x, push C x ≠ 0 → Disjoint (emptySites B) (C.odd ∪ C.pts)
  integrate : ∀ C x, push C x ≠ 0 → B.pts ⊆ C.pts
  retained : ∀ C x, push C x ≠ 0 → q.keep ⊆ C.odd
  diagonal : ∀ x, push B x = unitVal K sign * q.integrate j (extend x)
  kunneth : ∀ f, quotient (Y f) =
    ∑ C, character K (fun i => (q.slots i).val) C.odd f * push C (X C)

namespace FibreClass
variable {X : ExteriorZero K m r} (F : FibreClass X B q j)

theorem selected (C : Block m r) (h : ∀ i, (q.slots i).val ∈ C.odd)
    (hn : F.push C (X C) ≠ 0) : C = B := by
  have hp := F.integrate _ _ hn
  have hs := F.point _ _ hn
  have ho : C.odd = B.odd := by
    ext i
    constructor
    · intro hi
      by_contra hb
      exact disjoint_left.mp hs (mem_sdiff.mpr ⟨mem_univ _, fun h' =>
        (mem_union.mp h').elim hb (fun h'' => disjoint_left.mp C.disj hi (hp h''))⟩)
        (mem_union_left _ hi)
    · intro hi
      by_cases he : i ∈ q.keep
      · exact F.retained _ _ hn he
      · obtain ⟨k,hk⟩ := q.slots.surjective ⟨i, mem_sdiff.mpr ⟨hi,he⟩⟩
        simpa only [hk] using h k
  apply Block.ext ho
  apply Subset.antisymm _ hp
  intro i hi
  by_contra hb
  exact disjoint_left.mp hs (mem_sdiff.mpr ⟨mem_univ _, fun h' =>
    (mem_union.mp h').elim (fun h'' => disjoint_left.mp C.disj (ho.symm ▸ h'') hi) hb⟩)
    (mem_union_right _ hi)

theorem fibre (ht : j+t = B.half) :
    quotient (signed F.Y) = unitVal K F.sign * 2^(2*t) * coefficient (X B) d := by
  rw [quotient_signed]
  simp_rw [F.kunneth, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, odd_sum]
  rw [sum_eq_single B]
  · have hb : ∀ i, (q.slots i).val ∈ B.odd := fun i => (mem_sdiff.mp (q.slots i).property).1
    rw [ite_eq_left hb, F.diagonal, q.integration, ht, coefficient_eq]
    ring
  · intro C _ hne
    split
    · rename_i h
      rw [show F.push C (X C) = 0 from Classical.byContradiction fun hn => hne (F.selected C h hn), mul_zero]
    · rw [zero_mul]
  · simp

end FibreClass
end FibreClass

/-! ## The integral numerator of the projector

First the odd projection kills every block except the full one. On that
block the signed geometric permutation is an ordinary permutation of
placements. Transitivity gives the binomial denominator of the lift.
-/

abbrev Perm (j : ℕ) := Equiv.Perm (Fin (2*j))
abbrev Placement (j : ℕ) := Word (full j).odd (full j).half

def move (σ : Perm j) (A : Placement j) : Placement j :=
  ⟨A.val.map σ.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _,
    (card_map _).trans (mem_powersetCard.mp A.property).2⟩⟩

theorem move_mul (σ τ : Perm j) (A : Placement j) :
    move (σ*τ) A = move σ (move τ A) := by
  apply Subtype.ext
  simp only [move, map_map]
  rfl

theorem move_one (A : Placement j) : move 1 A = A := by
  apply Subtype.ext
  change A.val.map (Function.Embedding.refl _) = A.val
  simp

def moveEquiv (σ : Perm j) : Equiv.Perm (Placement j) where
  toFun := move σ
  invFun := move σ⁻¹
  left_inv A := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv A := by rw [← move_mul, mul_inv_cancel, move_one]

theorem symmetrize [CharZero K] (x : Placement j → K) (A : Placement j) :
    (∑ σ : Perm j, x (move σ A)) =
      ((2*j).factorial : K) * ((∑ B, x B) / ((2*j).choose j : K)) := by
  have h (B : Placement j) :
      (∑ σ : Perm j, x (move σ B)) = ∑ σ : Perm j, x (move σ A) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq A.val B.val
      ((mem_powersetCard.mp A.property).2.trans (mem_powersetCard.mp B.property).2.symm)
    have e : move τ A = B := Subtype.ext hτ
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change x (move σ B) = x (move (σ*τ) A)
    rw [move_mul, e]
  have hcard : Fintype.card (Placement j) = (2*j).choose j := by
    unfold Placement Word
    rw [Fintype.card_coe, card_powersetCard, (full j).size, full_half]
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr (choose_pos j).ne'), mul_comm]
  calc
    _ = ∑ B : Placement j, ∑ σ : Perm j, x (move σ B) := by
      simp_rw [h]
      rw [sum_const, card_univ, hcard, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      have e (σ : Perm j) : ∑ B, x (move σ B) = ∑ B, x B := Equiv.sum_comp (moveEquiv σ) x
      simp only [e, sum_const, card_univ, nsmul_eq_mul, Perm, Fintype.card_perm,
        Fintype.card_fin]

abbrev Mid (K : Type*) (j : ℕ) := ExteriorZero K (2*j) j

def invert (f : Choices j) (Y : Mid K j) : Mid K j :=
  fun B => character K id B.odd f • Y B

theorem odd_projection (Y : Mid K j) :
    (∑ f : Choices j, unitVal K (invSign f) • invert f Y) =
      (2 : K)^(2*j) • Pi.single (full j) (Y (full j)) := by
  funext B A
  simp only [Finset.sum_apply, Pi.smul_apply, invert, smul_eq_mul, ← mul_assoc, ← sum_mul,
    odd_sum]
  by_cases h : B = full j
  · subst B
    rw [ite_eq_left (show ∀ i, id i ∈ (full j).odd from fun _ => mem_univ _), Pi.single_eq_same]
  · have hn : ¬∀ i, id i ∈ B.odd := by
      intro ha
      apply h
      apply Block.ext
      · exact eq_univ_of_forall ha
      · apply eq_empty_iff_forall_notMem.mpr
        exact fun a h' => disjoint_left.mp B.disj (ha a) h'
    rw [ite_eq_right hn, zero_mul, Pi.single_eq_of_ne h, Pi.zero_apply, mul_zero]

/-- Geometric pullback by coordinate permutation. Only its action on the
all-odd block is used. The sign here is the Koszul sign. -/
structure Pullbacks (K : Type*) [Field K] (j : ℕ) where
  perm : Perm j → Mid K j →ₗ[K] Mid K j
  odd : ∀ σ (x : Placement j → K), perm σ (Pi.single (full j) x) =
    unitVal K (Equiv.Perm.sign σ) • Pi.single (full j) (fun A => x (move σ A))

def twistSign (g : Choices j × Perm j) := invSign g.1 * Equiv.Perm.sign g.2

def Pullbacks.act (L : Pullbacks K j) (g : Choices j × Perm j) (Y : Mid K j) :=
  L.perm g.2 (invert g.1 Y)

theorem unitVal_mul (x y : ℤˣ) : unitVal K (x*y) = unitVal K x * unitVal K y := by
  simp [unitVal]

theorem projector_numerator [CharZero K] (L : Pullbacks K j) (Y : Mid K j) :
    (∑ g, unitVal K (twistSign g) • L.act g Y) = (dJ j : K) • P Y := by
  rw [Fintype.sum_prod_type, sum_comm]
  have hs (σ : Perm j) :
      (∑ f : Choices j, unitVal K (twistSign (f,σ)) • L.act (f,σ) Y) =
        (2 : K)^(2*j) • Pi.single (full j) (fun A => Y (full j) (move σ A)) := by
    calc
      _ = unitVal K (Equiv.Perm.sign σ) •
          L.perm σ (∑ f, unitVal K (invSign f) • invert f Y) := by
        rw [map_sum, smul_sum]
        apply sum_congr rfl
        intro f _
        simp only [twistSign, Pullbacks.act, unitVal_mul, map_smul, smul_smul, mul_comm]
      _ = _ := by
        rw [odd_projection, map_smul, L.odd, smul_comm (unitVal K _),
          smul_smul (unitVal K _) (unitVal K _), unitVal_sq, one_smul]
  simp_rw [hs]
  funext B A
  by_cases he : B = full j
  · subst B
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, ← mul_sum,
      P, liftLine, symLift, (full j).size, full_half, quotient, coefficient, mul_one]
    rw [symmetrize, dJ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  · simp [Finset.sum_apply, Pi.smul_apply, P, liftLine, Pi.single_eq_of_ne he]

/-- Bilinearity in the actual ordered exterior coordinates. -/
def pairing (K : Type*) [Field K] (hm : m = 2*r) :
    ExteriorZero K m r →ₗ[K] ExteriorZero K m r →ₗ[K] K where
  toFun x :=
    { toFun := middlePair hm x
      map_add' := by
        intro y z
        simp only [middlePair, blockPair, ← sum_add_distrib]
        refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
        exact mul_add (x B A) (y (B.dual hm) _) (z (B.dual hm) _)
      map_smul' := by
        intro c y
        simp only [middlePair, blockPair, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
        exact mul_left_comm (x B A) c (y (B.dual hm) _) }
  map_add' := by
    intros
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, middlePair, blockPair,
      Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' := by
    intros
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, middlePair, blockPair,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem project_signed (Y : Choices t → Mid K j) :
    P (signed Y) = ∑ f, unitVal K (invSign f) • P (Y f) := by
  rw [P, quotient_signed]
  funext B A
  by_cases h : B = full j
  · subst B
    simp only [P, liftLine, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, symLift,
      smul_eq_mul, sum_div, mul_div_assoc]
  · simp [P, liftLine, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_of_ne h]


theorem signed_pairing [CharZero K] (L : Pullbacks K j) (Y : Choices t → Mid K j) :
    (dJ j : K) * middlePair rfl (signed Y) (P (signed Y)) =
      ∑ s : Summand j t, unitVal K (summandSign s) *
        middlePair rfl (Y s.1.1) (L.act s.2 (Y s.1.2)) := by
  let b := pairing K (m := 2*j) (r := j) rfl
  change (dJ j : K) • b (signed Y) (P (signed Y)) = _
  rw [← map_smul, project_signed, smul_sum, signed, map_sum b, LinearMap.sum_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  rw [map_smul b, LinearMap.smul_apply, map_sum, smul_sum]
  apply sum_congr rfl
  intro g _
  rw [smul_comm (dJ j : K), ← projector_numerator L, map_smul, map_sum, smul_sum, smul_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul]
  simp only [smul_eq_mul, summandSign, twistSign, unitVal_mul, mul_assoc]
  rfl


/-! ## Comparison with the integral cycle class and the graph -/

def root (S : Splitting O K) := left S (witness O) - right S (witness O)

/-- Integral Künneth comparison **before** the rational average. Over
the local splitting field, b is the balanced eigenmonomial in lattice
coordinates. The local class and graph use that same monomial and the
same rational mixed intersection. No local scalar or ratio is prescribed. -/
def LocalComparison (O : ImaginaryOrder) (p j : ℕ) (T : ℚ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
    ∃ (A : LocalAction O ℓ) (w : Letters j → ℤ_[ℓ]),
      let L := AlgebraicClosure ℚ_[ℓ]
      let ι := algebraMap ℚ_[ℓ] L
      ∃ (Z : Mid L j) (δ : L) (b : MvPolynomial (Fin 2) L),
        δ^2 = (O.disc : L) ∧ middlePair rfl Z (liftLine j (δ^j)) = (T : L) ∧
        MvPolynomial.map ι (MvPolynomial.map PadicInt.Coe.ringHom (wordQuotient w 1)) =
          MvPolynomial.C (quotient Z) * b ∧
        MvPolynomial.map ι (MvPolynomial.map PadicInt.Coe.ringHom (A.poly^j)) =
          MvPolynomial.C (δ^j) * b

theorem integral_quotients {T : ℚ} (h : LocalComparison O p j T) :
    IntegralQuotients O p j (T / graphSquare O j) := by
  intro ℓ hℓ hn
  obtain ⟨A,w,hw⟩ := h ℓ hn
  refine ⟨A,w,?_⟩
  obtain ⟨Z,δ,b,hδ,hT,hZ,hA⟩ := hw
  have hq := (ratio_formula hδ Z T hT).1
  rw [average_quotient_integral]
  let ι := algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  apply MvPolynomial.map_injective ι ι.injective
  rw [hZ, map_mul, MvPolynomial.map_C, map_ratCast, hA, hq, map_mul, mul_assoc]


/-- Intersection numbers with the individual translates of a graph
product determine the rational mixed pairing, over any splitting field. -/
def mixedNumber (n : Choices t → Choices j × Perm j → ℤ) : ℚ :=
  (↑(∑ f, ∑ g, (invSign f : ℤ) * (twistSign g : ℤ) * n f g) : ℚ) / dJ j

theorem mixed_number [CharZero K] (L : Pullbacks K j) (Y : Choices t → Mid K j)
    (G : Mid K j) (n : Choices t → Choices j × Perm j → ℤ)
    (h : ∀ f g, middlePair rfl (Y f) (L.act g G) = n f g) :
    middlePair rfl (signed Y) (P G) = (mixedNumber n : K) := by
  let b := pairing K (m := 2*j) (r := j) rfl
  rw [mixedNumber, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast,
    eq_div_iff (Nat.cast_ne_zero.mpr (dJ_pos j).ne'), mul_comm]
  change (dJ j : K) • b (signed Y) (P G) = _
  rw [← map_smul, ← projector_numerator L, signed, map_sum b, LinearMap.sum_apply,
    Int.cast_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [map_smul b, LinearMap.smul_apply, map_sum, smul_sum, Int.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Int.cast_mul, Int.cast_mul]
  exact congrArg (fun z => unitVal K (invSign f) * unitVal K (twistSign g) * z) (h f g)

section Extraction
variable {B : Block m r} {d : Sites m → K} {X : ExteriorZero K m r}
  {q : Pattern B.odd t d} {S : Splitting O K}

/-- Scheme-level inputs for one pattern. Y in the class comparison is
the family of effective pushforwards whose degrees are computed by cuts.
Inversions and permutations preserve the polarization. Only intersections
of individual effective terms enter the two comparisons. -/
structure Geometry (S : Splitting O K) (p D : ℕ) (X : ExteriorZero K m r)
    (B : Block m r) {d : Sites m → K} (q : Pattern B.odd t d) (j : ℕ) where
  cuts : FibreCuts B q j D
  cls : FibreClass X B q j
  action : Pullbacks K j
  test : ∀ s : Summand j t, Difference j (cuts.degree s.1.1) (cuts.degree s.1.2)
  compare : ∀ s : Summand j t,
    middlePair rfl (cls.Y s.1.1) (action.act s.2 (cls.Y s.1.2)) = (test s).intersection
  graph : Mid K j
  graphClass : quotient graph = root S ^ j
  numbers : Choices t → Choices j × Perm j → ℤ
  graphTest : ∀ f g, middlePair rfl (cls.Y f) (action.act g graph) = numbers f g
  localWords : LocalComparison O p j (mixedNumber numbers)

namespace Geometry
variable (G : Geometry S p D X B q j)

def expansion (ht : j+t = B.half) : Expansion j t D where
  deg := G.cuts.degree
  cut := G.cuts.bound ht
  intersection s := (G.test s).intersection
  products s := (G.test s).top

variable [CharZero K]

theorem compare_pairing (ht : j+t = B.half) :
    middlePair rfl (signed G.cls.Y) (P (signed G.cls.Y)) = ((G.expansion ht).pairing : K) := by
  rw [Expansion.pairing, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast,
    eq_div_iff (Nat.cast_ne_zero.mpr (dJ_pos j).ne'), mul_comm, signed_pairing G.action,
    Expansion.numerator, Int.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [G.compare, Expansion.term, Int.cast_mul, Int.cast_natCast]
  rfl

def extraction (ht : j+t = B.half) : Extraction O p j t D (coefficient (X B) d) where
  δ := root S
  split := mixed_discriminant S
  Z := signed G.cls.Y
  sign := G.cls.sign
  fibre := G.cls.fibre ht
  T := mixedNumber G.numbers
  mixedGraph := by
    have h := mixed_number G.action G.cls.Y G.graph G.numbers G.graphTest
    rwa [P, G.graphClass] at h
  localClasses := integral_quotients G.localWords
  terms := G.expansion ht
  compare := G.compare_pairing ht

end Geometry

/-- Supply geometric operations for all diagrams, independently of
whether the chosen cohomology class is detected. -/
def FibreRealization (S : Splitting O K) (p D : ℕ) (X : ExteriorZero K m r) : Prop :=
  ∀ (B : Block m r) (j : ℕ), 0 < j → j ≤ B.half →
    ∀ {d : Sites m → K} (q : Pattern B.odd (B.half-j) d),
      Nonempty (Geometry S p D X B q j)

/-- Section 5, including the signed degree budget and every comparison
needed by the arithmetic result. The construction works even for t = 0. -/
theorem section_5_fiber_intersection_extraction [CharZero K] (h : FibreRealization S p D X) :
    HasExtractions O p D X ∧
    ∀ (B : Block m r) (j : ℕ), 0 < j → j ≤ B.half →
    ∀ d, Diagram B.odd (B.half-j) d →
      ∃ E : Extraction O p j (B.half-j) D (coefficient (X B) d),
        m-r = (emptySites B).card + (B.half-j) + j ∧
        (∑ f, E.terms.deg f) ≤ 2^(2*(B.half-j)) * 2^(B.half-j) * D := by
  suffices H : ∀ (C : Block m r) (l : ℕ), 0 < l → l ≤ C.half →
      ∀ e, Diagram C.odd (C.half-l) e →
      ∃ E : Extraction O p l (C.half-l) D (coefficient (X C) e),
        m-r = (emptySites C).card + (C.half-l) + l ∧
        (∑ f, E.terms.deg f) ≤ 2^(2*(C.half-l)) * 2^(C.half-l) * D from
    ⟨fun k hk C hc e he _ => ⟨(H C k.val hk hc e he).choose⟩, H⟩
  intro C l hl hc e he
  obtain ⟨q⟩ := Pattern.of_diagram he
  obtain ⟨G⟩ := h C l hl hc q
  have ht := Nat.add_sub_of_le hc
  exact ⟨G.extraction ht, (FibreCuts.dimension (q := q) ht).1, G.cuts.variation ht⟩

end Extraction


/-! ## The real interval, over the splitting and original fields -/

def lowerConstant (r : ℕ) : ℝ := (scale r : ℝ)⁻¹

theorem lowerConstant_pos (r : ℕ) : 0 < lowerConstant r := by
  unfold lowerConstant scale
  positivity

def lowerCutoff (O : ImaginaryOrder) (r j : ℕ) : ℝ :=
  lowerConstant r * (O.disc.natAbs : ℝ) ^ (((j : ℝ)+1) / 2)

theorem lowerCutoff_eq (O : ImaginaryOrder) (r j : ℕ) :
    lowerCutoff O r j = Real.sqrt ((O.disc.natAbs : ℝ)^(j+1)) / scale r := by
  rw [lowerCutoff, lowerConstant, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
    Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm]

/-- Explicit sufficient size for every interval to be nonempty. -/
theorem interval_nonempty (O : ImaginaryOrder) (m r : ℕ)
    (h : (upperConstant m r / lowerConstant r)^2 ≤ (O.disc.natAbs : ℝ)) (j : ℕ) :
    cutoff O m r j ≤ lowerCutoff O r j := by
  have hd : 0 < (O.disc.natAbs : ℝ) := by
    exact_mod_cast (show 0 < O.disc.natAbs by have := disc_three O; omega)
  have hc := lowerConstant_pos r
  have hs := (Real.le_sqrt (div_nonneg (upperConstant_pos m r).le hc.le) hd.le).mpr h
  rw [cutoff, lowerCutoff, add_div, Real.rpow_add hd, ← Real.sqrt_eq_rpow,
    mul_comm (_ ^ _ : ℝ) (Real.sqrt _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hs

section Descent

variable {k H ι : Type*} [Field k] [Algebra k K] [AddCommGroup H] [Module k H]
  {S : Splitting O K} {Z : ι → H2 O} {a : H →ₗ[k] ExteriorZero K m r} {E : ℕ → H → Prop}
  {c : ℝ}

/-- Integral subvarieties may be used as the generating family. -/
def small (E : ℕ → H → Prop) (c : ℝ) : Set H :=
  {x | ∃ d : ℕ, (d : ℝ) ≤ c ∧ E d x}

def Wk (k : Type*) [Field k] [Module k H] (E : ℕ → H → Prop) (c : ℝ) :=
  Submodule.span k (small E c)

def splitSpan (a : H →ₗ[k] ExteriorZero K m r) (E : ℕ → H → Prop) (c : ℝ) :=
  Submodule.span K (a '' small E c)

/-- Descent with an actual generating basis. Scalar extension of the
whole ambient space is the only bijectivity hypothesis. -/
theorem basis_descent (ha : Function.Bijective (a.liftBaseChange K))
    (W : Submodule K (ExteriorZero K m r)) (hs : splitSpan a E c = W) {n : ℕ}
    (hn : finrank K W = n) :
    Wk k E c = (W.restrictScalars k).comap a ∧ finrank k (Wk k E c) = n ∧
    ∃ y : Fin n → H, (∀ i, y i ∈ small E c) ∧ LinearIndependent k y ∧
      Submodule.span k (Set.range y) = Wk k E c ∧ LinearIndependent K (a ∘ y) ∧
      Submodule.span K (Set.range (a ∘ y)) = W := by
  classical
  let v : small E c → ExteriorZero K m r := fun x => a x.val
  have hv : Set.range v = a '' small E c := by
    ext z
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  obtain ⟨κ,f,_,he,hi⟩ := exists_linearIndependent' K v
  let : Finite κ := hi.finite
  let : Fintype κ := Fintype.ofFinite κ
  rw [hv, show Submodule.span K (a '' small E c) = W from hs] at he
  have hc : Fintype.card κ = n := by rw [← finrank_span_eq_card hi, he, hn]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let y : Fin n → H := fun i => (f (e i)).val
  have hy : ∀ i, y i ∈ small E c := fun i => (f (e i)).property
  have hK : LinearIndependent K (a ∘ y) := hi.comp e e.injective
  have hk : LinearIndependent k y := LinearIndependent.of_comp a (hK.restrict_scalars' k)
  have hspan : Submodule.span K (Set.range (a ∘ y)) = W := by
    rw [← he]
    exact congrArg (Submodule.span K) (e.surjective.range_comp (v ∘ f))
  have h₁ : Submodule.span k (Set.range y) ≤ Wk k E c :=
    Submodule.span_mono (Set.range_subset_iff.mpr hy)
  have h₂ : Wk k E c ≤ (W.restrictScalars k).comap a := by
    apply Submodule.span_le.mpr
    intro x hx
    change a x ∈ W
    rw [← hs]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  have h₃ : (W.restrictScalars k).comap a ≤ Submodule.span k (Set.range y) := by
    intro x hx
    apply span_descent a ha
    have h : Set.range (a ∘ y) ⊆ a '' (Submodule.span k (Set.range y) : Set H) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨y i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
    exact Submodule.span_mono h (hspan.symm ▸ (show a x ∈ W from hx))
  have hw := le_antisymm h₁ (h₂.trans h₃)
  exact ⟨le_antisymm h₂ (h₃.trans h₁), by rw [← hw, finrank_span_eq_card hk, Fintype.card_fin],
    y, hy, hk, hw, hK, hspan⟩

variable [CharZero K]

omit [CharZero K] in
theorem product_span (surf : Surface Z) (ext : ExternalProducts Z S a E)
    (hc : cutoff O m r j ≤ c) :
    W (productCycles S m r) (cutoff O m r j) ≤ splitSpan a E c := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,hd,B,n,x,hx,rfl,rfl⟩
  obtain ⟨y,hy,he⟩ := ext B n x (effective_product surf hx)
  exact Submodule.subset_span ⟨y, ⟨_,hd.trans hc,hy⟩,he⟩

theorem split_upper (surf : Surface Z) (ext : ExternalProducts Z S a E)
    (hc : cutoff O m r j ≤ c) :
    Vle K m r j ≤ splitSpan a E c :=
  (cumulative_upper S m r j).trans (product_span surf ext hc)

theorem split_lower {e : ℕ} {b : ℤ} (hp : p.Prime) (he : 0 < e)
    (hdiv : O.disc ∣ b^2 - 4*(p : ℤ)^e) (hb : ¬(p : ℤ) ∣ b)
    (fib : ∀ d y, E d y → FibreRealization S p d (a y))
    (hc : c ≤ lowerCutoff O r j) : splitSpan a E c ≤ Vle K m r j := by
  rw [lowerCutoff_eq] at hc
  apply le_trans _ (cutoff_span (K := K) hp he hdiv hb j)
  apply Submodule.span_mono
  rintro _ ⟨y,⟨d,hd,hy⟩,rfl⟩
  exact ⟨d, (section_5_fiber_intersection_extraction (fib d y hy)).1, hd.trans hc⟩


/-- Concrete pure products and their orthogonal witnesses in this same
cycle span. In particular the discriminant normalization is the one
used for the graph in the extraction. -/
theorem product_witnesses (surf : Surface Z) (ext : ExternalProducts Z S a E)
    (hc : cutoff O m r j ≤ c) (B : Block m r) (hj : j ≤ B.half) :
    (root S)^2 = (O.disc : K) ∧
    ∃ (f : Sites m → K) (x : V K m r j), Diagram B.odd (B.half-j) f ∧ x ≠ 0 ∧
      coefficient (vector x B) f = 2^(B.half-j) * root S^j ∧ vector x ∈ splitSpan a E c ∧
      ∀ hm : m = 2*r, ∃ y : V K m r j, vector y ∈ splitSpan a E c ∧
        middlePair hm (vector x) (vector y) ≠ 0 ∧
        ∀ l, l ≠ j → ∀ z : V K m r l, middlePair hm (vector z) (vector y) = 0 := by
  obtain ⟨f,x,hd,_,_,hn,he,hx⟩ := pure_product S B hj
  have h := product_span surf ext hc
  refine ⟨mixed_discriminant S, f,x,hd,hn,he,h hx,fun hm => ?_⟩
  obtain ⟨y,hy,hp,ho⟩ := middle_product_pairings S hm x hn
  exact ⟨y,h hy,hp,ho⟩

end Descent

/-! ## Middle degree: rank and a nonsingular minor on generators -/

section Middle
variable {n : ℕ}

def gram (hm : m = 2*r) (x : Fin n → ExteriorZero K m r) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i l => middlePair hm (x i) (x l)

def rows (hm : m = 2*r) (W : Submodule K (ExteriorZero K m r))
    (x : Fin n → ExteriorZero K m r) : W →ₗ[K] (Fin n → K) where
  toFun z i := pairing K hm z.val (x i)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem gram_rank_le (hm : m = 2*r) (W : Submodule K (ExteriorZero K m r))
    (x : Fin n → ExteriorZero K m r) (hx : ∀ i, x i ∈ W) :
    (gram hm x).rank ≤ finrank K W := by
  rw [Matrix.rank_eq_finrank_span_row]
  apply le_trans _ (LinearMap.finrank_range_le (rows hm W x))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨x i,hx i⟩,rfl⟩

theorem gram_nonsingular [CharZero K] (hm : m = 2*r)
    (x : Fin n → ExteriorZero K m r) (hi : LinearIndependent K x)
    (hs : Submodule.span K (Set.range x) = Vle K m r j) :
    (gram hm x).det ≠ 0 ∧ (gram hm x).rank = n := by
  let W := Vle K m r j
  have hx : ∀ i, x i ∈ W := fun i =>
    (show Submodule.span K (Set.range x) ≤ W from hs.le) (Submodule.subset_span ⟨i,rfl⟩)
  let y : Fin n → W := fun i => ⟨x i, hx i⟩
  have hy : LinearIndependent K y := LinearIndependent.of_comp W.subtype hi
  have hk : LinearMap.ker (rows hm W x) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have h := LinearMap.mem_ker.mp hz
    change z = 0
    apply Subtype.ext
    by_contra hn
    obtain ⟨w,hw,hnw⟩ := cumulative_perfect hm z.property hn
    have hle : W ≤ LinearMap.ker (pairing K hm z.val) := by
      apply le_trans (show W ≤ Submodule.span K (Set.range x) from hs.ge)
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun h i)
    exact hnw (LinearMap.mem_ker.mp (hle hw))
  have hu : IsUnit (gram hm x) := Matrix.linearIndependent_rows_iff_isUnit.mp
    (hy.map' (rows hm W x) hk)
  exact ⟨((gram hm x).isUnit_iff_isUnit_det.mp hu).ne_zero,
    (Matrix.rank_of_isUnit _ hu).trans (Fintype.card_fin _)⟩

/-- For an intersection matrix computed as rational numbers, comparison
of entries suffices to descend nonsingularity and the rank as well. -/
theorem rational_rank [CharZero K] {hm : m = 2*r} {x : Fin n → ExteriorZero K m r}
    (h : (gram hm x).det ≠ 0) (M : Matrix (Fin n) (Fin n) ℚ)
    (he : ∀ i l, (M i l : K) = middlePair hm (x i) (x l)) :
    M.det ≠ 0 ∧ M.rank = n := by
  let f := algebraMap ℚ K
  have hM : f.mapMatrix M = gram hm x := by
    ext i l
    simpa [f, gram] using he i l
  have hn : M.det ≠ 0 := by
    intro e
    apply h
    rw [← hM, ← RingHom.map_det, e, map_zero]
  exact ⟨hn,(Matrix.rank_of_det_ne_zero hn).trans (Fintype.card_fin _)⟩

end Middle


section Thresholds
variable {k H ι : Type*} [Field k] [Algebra k K] [AddCommGroup H] [Module k H]
  {S : Splitting O K} {Z : ι → H2 O} {a : H →ₗ[k] ExteriorZero K m r} {E : ℕ → H → Prop}
  {c : ℝ}

/-- Finite effective sums, with repetition accounting for multiplicities. -/
inductive EffectiveSum (E : ℕ → H → Prop) : ℕ → H → Prop where
  | zero : EffectiveSum E 0 0
  | add {d e : ℕ} {x y : H} (hx : E d x) (hy : EffectiveSum E e y) :
      EffectiveSum E (d+e) (x+y)

theorem effective_span (k : Type*) [Field k] [Module k H] (E : ℕ → H → Prop) (c : ℝ) :
    Wk k (EffectiveSum E) c = Wk k E c := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨e,he,hy⟩
    induction hy with
    | zero => exact Submodule.zero_mem _
    | @add d e x y hx _ ih =>
      rw [Nat.cast_add] at he
      exact Submodule.add_mem _ (Submodule.subset_span ⟨d, (le_add_of_nonneg_right
        (Nat.cast_nonneg _)).trans he,hx⟩) (ih ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans he))
  · apply Submodule.span_mono
    rintro x ⟨d,hd,hx⟩
    exact ⟨d,hd,by simpa using EffectiveSum.add hx (.zero : EffectiveSum E 0 0)⟩

variable [CharZero K]

/-- The exact inequalities of page 5, for a single detected component
before passing to a span. The two bounds concern the same pairing. -/
theorem detected_bound {e : ℕ} {b : ℤ} (hp : p.Prime) (he : 0 < e)
    (hdiv : O.disc ∣ b^2 - 4*(p : ℤ)^e) (hb : ¬(p : ℤ) ∣ b)
    {X : ExteriorZero K m r} (fib : FibreRealization S p D X)
    (l : Fin (r+1)) (hl : 0 < l.val) (hn : (decomposition K m r).symm X l ≠ 0) :
    ∃ (t : ℕ) (z : K) (F : Extraction O p l.val t D z), l.val+t ≤ r ∧ z ≠ 0 ∧
      |(O.disc : ℚ)|^l.val / ((dJ l.val : ℚ) * (2*l.val).choose l.val) ≤
        |F.terms.pairing| ∧
      |F.terms.pairing| ≤ intersectionFactor l.val * 2^(6*t) * (D : ℚ)^2 := by
  obtain ⟨B,hB,f,hf,hz⟩ := (component_detected_iff X l).mp hn
  obtain ⟨F⟩ := (section_5_fiber_intersection_extraction fib).1 l hl B hB f hf hz
  exact ⟨_,_,F, by have := B.degree; omega, hz, section_7_arithmetic_bound hp he hdiv hb hz F⟩


/-- Exact intersection rank, including a full-size minor on generators
and the upper bound for matrices of arbitrary size. -/
def MiddleRank (a : H →ₗ[k] ExteriorZero K m r) (E : ℕ → H → Prop)
    (c : ℝ) (n : ℕ) (hm : m = 2*r) : Prop :=
  (∀ (l : ℕ) (x : Fin l → H), (∀ i, x i ∈ Wk k E c) → (gram hm (a ∘ x)).rank ≤ n) ∧
  ∃ y : Fin n → H, (∀ i, y i ∈ small E c) ∧ LinearIndependent k y ∧
    Submodule.span k (Set.range y) = Wk k E c ∧
    (gram hm (a ∘ y)).det ≠ 0 ∧ (gram hm (a ∘ y)).rank = n ∧
    ∀ M : Matrix (Fin n) (Fin n) ℚ, (∀ i l, (M i l : K) = middlePair hm (a (y i)) (a (y l))) →
      M.det ≠ 0 ∧ M.rank = n

/-- Both sides of the scalar extension, with the rank over k itself.
No finite dimension or descended basis of the filtered space is assumed. -/
structure AtLayer (a : H →ₗ[k] ExteriorZero K m r) (E : ℕ → H → Prop) (c : ℝ) (j : ℕ) :
    Prop where
  split : splitSpan a E c = Vle K m r j
  descended : Wk k E c = ((Vle K m r j).restrictScalars k).comap a
  effective : Wk k (EffectiveSum E) c = Wk k E c
  dimension : finrank k (Wk k E c) = u m r 0 - u m r (j+1)
  middle : ∀ hm : m = 2*r, MiddleRank a E c (u m r 0 - u m r (j+1)) hm

theorem at_layer (ha : Function.Bijective (a.liftBaseChange K))
    (h : splitSpan a E c = Vle K m r j) : AtLayer a E c j := by
  obtain ⟨he,hd,y,hy,hi,hs,hK,hspan⟩ :=
    basis_descent ha _ h (cumulative_dimension K m r j)
  refine ⟨h,he,effective_span k E c,hd,fun hm => ⟨?_,?_⟩⟩
  · intro l x hx
    rw [← cumulative_dimension K m r j]
    apply gram_rank_le
    intro i
    exact (he.le (hx i))
  · obtain ⟨hne,hr⟩ := gram_nonsingular hm _ hK hspan
    exact ⟨y,hy,hi,hs,hne,hr,fun M hM => rational_rank hne M hM⟩

theorem last_layer (surf : Surface Z) (ext : ExternalProducts Z S a E)
    (ha : Function.Bijective (a.liftBaseChange K))
    (hc : cutoff O m r (min r (m-r)) ≤ c) :
    AtLayer a E c (min r (m-r)) ∧ Wk k E c = ⊤ := by
  have h := split_upper surf ext hc
  have htop : splitSpan a E c = ⊤ := top_unique (by rwa [← last_scale K m r])
  have hl := at_layer ha (htop.trans (last_scale K m r).symm)
  refine ⟨hl, ?_⟩
  rw [hl.descended, last_scale]
  exact top_unique (fun _ _ => Submodule.mem_top)

/-- Section 7 and Theorem 2.1. The geometric assumptions are the surface
and external products of G1 and the fibre, comparison and numerical
operations above. In particular, no premise asserts the existence of an
extraction, a bound, a lower inclusion or the rank of any span. -/
theorem section_7_difference_map_nef_bound {e : ℕ} {b : ℤ} (hp : p.Prime) (he : 0 < e)
    (hdiv : O.disc ∣ b^2 - 4*(p : ℤ)^e) (hb : ¬(p : ℤ) ∣ b)
    (surf : Surface Z) (ext : ExternalProducts Z S a E)
    (ha : Function.Bijective (a.liftBaseChange K))
    (fib : ∀ d y, E d y → FibreRealization S p d (a y)) :
    (∀ (l u v : ℕ) (G : Difference l u v), Nonempty (TopProducts l u v G.intersection) ∧
      0 ≤ (G.intersection : ℚ) ∧ (G.intersection : ℚ) ≤
        2^(2*l) * ((2*l).choose l : ℚ) / (2*l).factorial * u * v) ∧
    0 < upperConstant m r ∧ 0 < lowerConstant r ∧
    (∀ j, finrank K (V K m r j) = u m r j - u m r (j+1)) ∧
    (∀ j ≤ min r (m-r), Vle K m r j ≤ splitSpan a E (cutoff O m r j) ∧
      ((Vle K m r j).restrictScalars k).comap a ≤ Wk k E (cutoff O m r j)) ∧
    (∀ j < min r (m-r), splitSpan a E (lowerCutoff O r j) ≤ Vle K m r j ∧
      Wk k E (lowerCutoff O r j) ≤ ((Vle K m r j).restrictScalars k).comap a) ∧
    (∀ j < min r (m-r), ∀ D : ℝ, cutoff O m r j ≤ D →
      D ≤ lowerConstant r * (O.disc.natAbs : ℝ) ^ (((j : ℝ)+1)/2) →
      AtLayer a E D j) ∧
    (∀ D : ℝ, cutoff O m r (min r (m-r)) ≤ D →
      AtLayer a E D (min r (m-r)) ∧ Wk k E D = ⊤) := by
  refine ⟨fun _ _ _ G => G.bound, upperConstant_pos m r, lowerConstant_pos r,
    sl2_dim_formula K m r, fun l _ => ⟨split_upper surf ext le_rfl,
      upper_bound_of_cycle_map surf S a ha E ext l⟩, ?_, ?_,
    fun _ hc => last_layer surf ext ha hc⟩
  · intro l _
    have hl := split_lower (j := l) hp he hdiv hb fib le_rfl
    refine ⟨hl, Submodule.span_le.mpr ?_⟩
    intro x hx
    exact hl (Submodule.subset_span ⟨x,hx,rfl⟩)
  · intro l _ D hD hD'
    exact at_layer ha (le_antisymm (split_lower hp he hdiv hb fib hD')
      (split_upper surf ext hD))

/-- The integral version only needs comparison on the individual
generators. Its rank is the largest size of a nonsingular intersection
matrix supported on such generators. -/
theorem intersection_rank (L : AtLayer a E c j) (hm : m = 2*r)
    (hint : ∀ x ∈ small E c, ∀ y ∈ small E c, ∃ z : ℤ, (z : K) = middlePair hm (a x) (a y)) :
    IsGreatest {n : ℕ | ∃ (x : Fin n → H) (M : Matrix (Fin n) (Fin n) ℤ),
      (∀ i, x i ∈ small E c) ∧ (∀ i l, (M i l : K) = middlePair hm (a (x i)) (a (x l))) ∧
      M.det ≠ 0} (u m r 0 - u m r (j+1)) := by
  obtain ⟨hu,y,hy,_,_,hne,_⟩ := L.middle hm
  have hdet {n : ℕ} (x : Fin n → H) (M : Matrix (Fin n) (Fin n) ℤ)
      (hc : ∀ i l, (M i l : K) = middlePair hm (a (x i)) (a (x l))) :
      (gram hm (a ∘ x)).det ≠ 0 ↔ M.det ≠ 0 := by
    have hM : (algebraMap ℤ K).mapMatrix M = gram hm (a ∘ x) := by
      ext i l
      simpa [gram] using hc i l
    rw [← hM, ← RingHom.map_det]
    simp
  constructor
  · choose f hf using fun i l => hint _ (hy i) _ (hy l)
    exact ⟨y,Matrix.of f,hy,hf,(hdet y (Matrix.of f) hf).mp hne⟩
  · rintro n ⟨x,M,hx,he,hn⟩
    have h := hu n x fun i => Submodule.subset_span (hx i)
    rwa [Matrix.rank_of_det_ne_zero ((hdet x M he).mpr hn), Fintype.card_fin] at h

/-- The last entry of each row is reached at the last scale. -/
def middleTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,1,0,3), (2,1,1,4), (4,2,0,20), (4,2,1,35), (4,2,2,36),
   (6,3,0,175), (6,3,1,364), (6,3,2,399), (6,3,3,400)]

omit [CharZero K] in
theorem table_ranks (L : AtLayer a E c j) {n : ℕ} (h : (m,r,j,n) ∈ middleTable) :
    finrank k (Wk k E c) = n ∧ ∃ hm : m = 2*r, MiddleRank a E c n hm := by
  have checkRows : ∀ v ∈ middleTable, v.1 = 2*v.2.1 ∧
      u v.1 v.2.1 0 - u v.1 v.2.1 (v.2.2.1+1) = v.2.2.2 := by decide
  obtain ⟨hm,hn⟩ := checkRows _ h
  change u m r 0 - u m r (j+1) = n at hn
  rw [← hn]
  exact ⟨L.dimension,hm,L.middle hm⟩

end Thresholds

end Proofs.EllipticThresholds.ET_G2
