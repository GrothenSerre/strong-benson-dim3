import Mathlib

/-!
# Strong Benson conjecture, dimension three

Ninth Lean 4 / mathlib version. Lean Live reported only standard axioms
for all seven checked declarations in version 8, including the main theorem.
Version 9 moves the heartbeat option before the theorem docstring to fix
the one reported syntax error. Version 9 has been successfully verified in Lean 4 with mathlib, without compilation errors, sorry declarations or additional axioms.

We work with End(V) = V ⊗ V* and conjugation, and express indecomposability
by the absence of nontrivial equivariant idempotent matrices. We use a
rank-of-the-norm argument instead of importing syzygies / Krull–Schmidt.
No assumption of faithfulness is needed: all order calculations are in
ρ(G). No algebraic closure is needed for the proposed argument.
-/

namespace StrongBenson3

open Matrix

abbrev M3 (k : Type*) := Matrix (Fin 3) (Fin 3) k

variable {k : Type*} [Field k] [CharP k 2]
variable {G : Type*} [Group G]

/-- The three coordinates of a unitriangular matrix. -/
def ut (a b c : k) : M3 k :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

def E (i j : Fin 3) : M3 k := fun r s => if r = i ∧ s = j then 1 else 0

lemma two_zero : (2 : k) = 0 := by
  exact CharP.cast_eq_zero k 2

lemma add_self_zero (x : k) : x + x = 0 := by
  calc
    x + x = 2 * x := by ring
    _ = 0 := by rw [two_zero, zero_mul]

lemma neg_eq_self (x : k) : -x = x := by
  calc
    -x = -x + (x + x) := by rw [add_self_zero, add_zero]
    _ = x := by abel

lemma ut_mul (a b c d e f : k) :
    ut a b c * ut d e f = ut (a+d) (b+e) (c+f+a*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ut, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma ut_zero : ut (0 : k) 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ut, Matrix.one_apply]

lemma ut_square (a b c : k) : ut a b c * ut a b c = ut 0 0 (a*b) := by
  rw [ut_mul, add_self_zero, add_self_zero, add_self_zero, zero_add]

lemma ut_fourth (a b c : k) : (ut a b c)^4 = 1 := by
  calc
    (ut a b c)^4 = (ut a b c * ut a b c) * (ut a b c * ut a b c) := by
      noncomm_ring
    _ = 1 := by rw [ut_square, ut_square, zero_mul, ut_zero]

lemma ut_inv (a b c : k) : ut a b c * ut a b (c+a*b) = 1 := by
  rw [ut_mul, add_self_zero, add_self_zero]
  have h : c + (c+a*b) + a*b = 0 := by
    rw [← add_assoc, add_self_zero, zero_add, add_self_zero]
  rw [h, ut_zero]

/-- Equivalent to indecomposability of the represented three-dimensional
module: an equivariant idempotent gives image ⊕ kernel, and conversely. -/
def Indecomp (ρ : G →* M3 k) : Prop :=
  ∀ P : M3 k, P * P = P → (∀ g, P * ρ g = ρ g * P) → P = 0 ∨ P = 1

/-- Extract the group law on the two superdiagonal coordinates. -/
lemma coordinates_add (ρ : G →* M3 k) (a b c : G → k)
    (hu : ∀ g, ρ g = ut (a g) (b g) (c g)) (g h : G) :
    a (g*h) = a g + a h ∧ b (g*h) = b g + b h := by
  have he : ut (a (g*h)) (b (g*h)) (c (g*h)) =
      ut (a g + a h) (b g + b h) (c g + c h + a g * b h) := by
    rw [← hu (g*h), map_mul, hu g, hu h, ut_mul]
  constructor
  · simpa [ut] using congrArg (fun M : M3 k => M 0 1) he
  · simpa [ut] using congrArg (fun M : M3 k => M 1 2) he

/-- If no element has a(g)b(g) ≠ 0, one entire coordinate vanishes. -/
lemma one_superdiagonal_zero (ρ : G →* M3 k) (a b c : G → k)
    (hu : ∀ g, ρ g = ut (a g) (b g) (c g))
    (hz : ∀ g, a g * b g = 0) :
    (∀ g, a g = 0) ∨ (∀ g, b g = 0) := by
  classical
  by_cases ha : ∃ g, a g ≠ 0
  · right
    obtain ⟨g, hg⟩ := ha
    have hb : b g = 0 := (mul_eq_zero.mp (hz g)).resolve_left hg
    intro h
    by_contra hh
    have hah : a h = 0 := (mul_eq_zero.mp (hz h)).resolve_right hh
    obtain ⟨hm₁, hm₂⟩ := coordinates_add ρ a b c hu g h
    have H := hz (g*h)
    rw [hm₁, hm₂, hah, hb, add_zero, zero_add] at H
    exact (mul_ne_zero hg hh) H
  · left
    intro g
    by_contra hg
    exact ha ⟨g, hg⟩

/-- An elementary idempotent which splits a row-type representation when
all (a,c) are proportional to a fixed nonzero row. -/
lemma row_projection (a c t : k) (h : a*t+c = 0) :
    let P : M3 k := !![0,0,0; 0,0,t; 0,0,1]
    P * ut a 0 c = ut a 0 c * P := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ut, Matrix.mul_apply, Fin.sum_univ_three, h]

lemma col_projection (b c t : k) (h : c+t*b = 0) :
    let P : M3 k := !![1,t,0; 0,0,0; 0,0,0]
    P * ut 0 b c = ut 0 b c * P := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ut, Matrix.mul_apply, Fin.sum_univ_three, h]

/-- The row-type Klein four case: indecomposability forces two independent
rows. In characteristic two the determinant has a plus sign. -/
lemma row_independent (ρ : G →* M3 k) (a c : G → k)
    (hu : ∀ g, ρ g = ut (a g) 0 (c g)) (hi : Indecomp ρ) :
    ∃ g h, a g*c h + c g*a h ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ g h, a g*c h + c g*a h = 0 := by
    intro g h
    by_contra H
    exact hn ⟨g,h,H⟩
  by_cases ha : ∃ g, a g ≠ 0
  · obtain ⟨g,hg⟩ := ha
    let t := c g / a g
    let P : M3 k := !![0,0,0;0,0,t;0,0,1]
    have hp : P*P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    have hc : ∀ h, P*ρ h = ρ h*P := by
      intro h
      rw [hu h]
      apply row_projection
      change a h * (c g / a g) + c h = 0
      apply (mul_left_cancel₀ hg)
      rw [mul_zero]
      calc
        a g * (a h * (c g / a g) + c h) = a g*c h+c g*a h := by
          field_simp [hg] <;> ring
        _ = 0 := hz g h
    rcases hi P hp hc with H | H
    · have H' := congrArg (fun M : M3 k => M 2 2) H
      simpa [P] using H'
    · have H' := congrArg (fun M : M3 k => M 0 0) H
      simpa [P, Matrix.one_apply] using H'
  · have ha' : ∀ g, a g = 0 := by
      intro g
      by_contra H
      exact ha ⟨g,H⟩
    let P : M3 k := !![0,0,0;0,1,0;0,0,0]
    have hp : P*P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    have hc : ∀ h, P*ρ h = ρ h*P := by
      intro h
      rw [hu h, ha' h]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, ut, Matrix.mul_apply, Fin.sum_univ_three]
    rcases hi P hp hc with H | H
    · have H' := congrArg (fun M : M3 k => M 1 1) H
      simpa [P] using H'
    · have H' := congrArg (fun M : M3 k => M 0 0) H
      simpa [P, Matrix.one_apply] using H'

/-- The column-type case, dual to the preceding lemma. -/
lemma col_independent (ρ : G →* M3 k) (b c : G → k)
    (hu : ∀ g, ρ g = ut 0 (b g) (c g)) (hi : Indecomp ρ) :
    ∃ g h, b g*c h + c g*b h ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ g h, b g*c h + c g*b h = 0 := by
    intro g h
    by_contra H
    exact hn ⟨g,h,H⟩
  by_cases hb : ∃ g, b g ≠ 0
  · obtain ⟨g,hg⟩ := hb
    let t := c g / b g
    let P : M3 k := !![1,t,0;0,0,0;0,0,0]
    have hp : P*P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    have hc : ∀ h, P*ρ h = ρ h*P := by
      intro h
      rw [hu h]
      apply col_projection
      change c h + (c g / b g) * b h = 0
      apply (mul_left_cancel₀ hg)
      rw [mul_zero]
      calc
        b g * (c h + (c g / b g)*b h) = b g*c h+c g*b h := by
          field_simp [hg] <;> ring
        _ = 0 := hz g h
    rcases hi P hp hc with H | H
    · have H' := congrArg (fun M : M3 k => M 0 0) H
      simpa [P] using H'
    · have H' := congrArg (fun M : M3 k => M 2 2) H
      simpa [P, Matrix.one_apply] using H'
  · have hb' : ∀ g, b g = 0 := by
      intro g
      by_contra H
      exact hb ⟨g,H⟩
    let P : M3 k := !![0,0,0;0,1,0;0,0,0]
    have hp : P*P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    have hc : ∀ h, P*ρ h = ρ h*P := by
      intro h
      rw [hu h, hb' h]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, ut, Matrix.mul_apply, Fin.sum_univ_three]
    rcases hi P hp hc with H | H
    · have H' := congrArg (fun M : M3 k => M 1 1) H
      simpa [P] using H'
    · have H' := congrArg (fun M : M3 k => M 0 0) H
      simpa [P, Matrix.one_apply] using H'

/-- Exactly the three cases needed in the original subgroup argument.
In the row/column cases the two displayed elements generate C₂ × C₂
in the image; in the first case g has order four in the image. -/
lemma subgroup_cases (ρ : G →* M3 k) (a b c : G → k)
    (hu : ∀ g, ρ g = ut (a g) (b g) (c g)) (hi : Indecomp ρ) :
    (∃ g, a g*b g ≠ 0) ∨
    ((∀ g, b g = 0) ∧ ∃ g h, a g*c h+c g*a h ≠ 0) ∨
    ((∀ g, a g = 0) ∧ ∃ g h, b g*c h+c g*b h ≠ 0) := by
  classical
  by_cases H : ∃ g, a g*b g ≠ 0
  · exact Or.inl H
  · have hz : ∀ g, a g*b g = 0 := by
      intro g
      by_contra hg
      exact H ⟨g,hg⟩
    rcases one_superdiagonal_zero ρ a b c hu hz with ha | hb
    · right; right
      exact ⟨ha, col_independent ρ b c (fun g => by simpa [ha g] using hu g) hi⟩
    · right; left
      exact ⟨hb, row_independent ρ a c (fun g => by simpa [hb g] using hu g) hi⟩

/-! ## Conjugation and the norm witnesses -/

/-- Two-sided multiplication as a linear map on the matrix space. -/
def sandwich (P Q : M3 k) : Module.End k (M3 k) where
  toFun X := P * X * Q
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by simp [mul_smul_comm, smul_mul_assoc]

def conj (ρ : G →* M3 k) (g : G) : Module.End k (M3 k) :=
  sandwich (ρ g) (ρ g⁻¹)

def diff (ρ : G →* M3 k) (g : G) : Module.End k (M3 k) :=
  conj ρ g - LinearMap.id

/-- The order-four norm, expressed as (Ad h - 1)(Ad g - 1).
Use h = g² in the cyclic case (or the other way round), and two distinct
involutions in the Klein four case. -/
def normPair (ρ : G →* M3 k) (g h : G) : Module.End k (M3 k) :=
  (diff ρ h).comp (diff ρ g)

lemma inverse_ut (ρ : G →* M3 k) (g : G) (a b c : k)
    (hg : ρ g = ut a b c) : ρ g⁻¹ = ut a b (c+a*b) := by
  have hleft : ρ g⁻¹ * ρ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  calc
    ρ g⁻¹ = ρ g⁻¹ * 1 := by rw [mul_one]
    _ = ρ g⁻¹ * (ut a b c * ut a b (c+a*b)) := by rw [ut_inv]
    _ = ut a b (c+a*b) := by rw [← hg, ← mul_assoc, hleft, one_mul]

def deltaUT (a b c : k) (X : M3 k) : M3 k :=
  ut a b c * X * ut a b (c+a*b) - X

lemma diff_ut (ρ : G →* M3 k) (g : G) (a b c : k)
    (hg : ρ g = ut a b c) (X : M3 k) :
    diff ρ g X = deltaUT a b c X := by
  change ρ g * X * ρ g⁻¹ - X = _
  rw [inverse_ut ρ g a b c hg, hg] <;> rfl

lemma norm_ut (ρ : G →* M3 k) (g h : G) (a b c d e f : k)
    (hg : ρ g = ut a b c) (hh : ρ h = ut d e f) (X : M3 k) :
    normPair ρ g h X = deltaUT d e f (deltaUT a b c X) := by
  change diff ρ h (diff ρ g X) = _
  rw [diff_ut ρ g a b c hg, diff_ut ρ h d e f hh]

/-- A useful certificate: the norm images of two vectors are independent,
expressed without choosing a basis for its image. -/
def TwoImages (N : Module.End k (M3 k)) : Prop :=
  ∃ X Y : M3 k, ∀ s t : k, s • N X + t • N Y = 0 → s = 0 ∧ t = 0

/-- A concrete way to verify independence of two norm images. -/
lemma two_images_of_entries (N : Module.End k (M3 k))
    (X Y : M3 k) (i j r q : Fin 3)
    (hx : N X i j ≠ 0) (hy0 : N Y i j = 0) (hy : N Y r q ≠ 0) :
    TwoImages N := by
  refine ⟨X,Y,?_⟩
  intro s t H
  have H1 := congrArg (fun M : M3 k => M i j) H
  have H2 := congrArg (fun M : M3 k => M r q) H
  change s * N X i j + t * N Y i j = 0 at H1
  change s * N X r q + t * N Y r q = 0 at H2
  rw [hy0, mul_zero, add_zero] at H1
  have hs : s = 0 := (mul_eq_zero.mp H1).resolve_right hx
  rw [hs, zero_mul, zero_add] at H2
  exact ⟨hs, (mul_eq_zero.mp H2).resolve_right hy⟩

/-- Algebraic conditions sufficient for the norm rank bound. -/
def NormConditions {V : Type*} [AddCommGroup V] [Module k V]
    (A B : Module.End k V) : Prop :=
  (∀ x, A (A x) = 0) ∧
  (∀ x, B (A x) = A (B x)) ∧
  (∀ x, B (B (A x)) = 0)

/-- Conjugation depends only on the represented matrix. -/
lemma conj_eq_of_image (ρ : G →* M3 k) {g h : G}
    (H : ρ g = ρ h) : conj ρ g = conj ρ h := by
  have hg : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hh : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hi : ρ g⁻¹ = ρ h⁻¹ := by
    calc
      ρ g⁻¹ = ρ g⁻¹ * (ρ h * ρ h⁻¹) := by rw [hh, mul_one]
      _ = ρ h⁻¹ := by rw [← H, ← mul_assoc, hg, one_mul]
  simp only [conj, H, hi]

lemma conj_one (ρ : G →* M3 k) (X : M3 k) : conj ρ 1 X = X := by
  change ρ 1 * X * ρ (1 : G)⁻¹ = X
  simp

lemma conj_mul_apply (ρ : G →* M3 k) (g h : G) (X : M3 k) :
    conj ρ g (conj ρ h X) = conj ρ (g*h) X := by
  change ρ g * (ρ h * X * ρ h⁻¹) * ρ g⁻¹ = ρ (g*h) * X * ρ (g*h)⁻¹
  simp only [_root_.mul_inv_rev, map_mul, mul_assoc]

lemma matrix_add_self_zero (X : M3 k) : X + X = 0 := by
  ext i j
  change X i j + X i j = 0
  exact add_self_zero _

lemma diff_square_apply (ρ : G →* M3 k) (g : G) (X : M3 k) :
    diff ρ g (diff ρ g X) = diff ρ (g*g) X := by
  change conj ρ g (conj ρ g X - X) - (conj ρ g X - X) = conj ρ (g*g) X - X
  rw [map_sub, conj_mul_apply]
  calc
    _ = conj ρ (g*g) X - X - (conj ρ g X + conj ρ g X) + (X + X) := by abel
    _ = _ := by rw [matrix_add_self_zero, matrix_add_self_zero, sub_zero, add_zero]

lemma diff_square_zero_of_image (ρ : G →* M3 k) (g : G)
    (H : ρ g * ρ g = 1) (X : M3 k) : diff ρ g (diff ρ g X) = 0 := by
  rw [diff_square_apply]
  have he : ρ (g*g) = ρ 1 := by rw [map_mul, map_one, H]
  change conj ρ (g*g) X - X = 0
  rw [conj_eq_of_image ρ he, conj_one, sub_self]

lemma diff_comm_of_image (ρ : G →* M3 k) (g h : G)
    (H : ρ h * ρ g = ρ g * ρ h) (X : M3 k) :
    diff ρ h (diff ρ g X) = diff ρ g (diff ρ h X) := by
  change conj ρ h (conj ρ g X - X) - (conj ρ g X - X) =
    conj ρ g (conj ρ h X - X) - (conj ρ h X - X)
  have he : ρ (h*g) = ρ (g*h) := by simpa only [map_mul] using H
  rw [map_sub, map_sub, conj_mul_apply, conj_mul_apply, conj_eq_of_image ρ he]
  abel

lemma norm_of_involutions (ρ : G →* M3 k) (g h : G)
    (hg : ρ g * ρ g = 1) (hh : ρ h * ρ h = 1)
    (hc : ρ h * ρ g = ρ g * ρ h) : NormConditions (diff ρ g) (diff ρ h) := by
  exact ⟨diff_square_zero_of_image ρ g hg, diff_comm_of_image ρ g h hc,
    fun X => diff_square_zero_of_image ρ h hh (diff ρ g X)⟩

lemma norm_of_square (ρ : G →* M3 k) (u : G)
    (H : ρ (u*u) * ρ (u*u) = 1) : NormConditions (diff ρ (u*u)) (diff ρ u) := by
  refine ⟨diff_square_zero_of_image ρ (u*u) H, ?_, ?_⟩
  · intro X
    rw [← diff_square_apply ρ u X, ← diff_square_apply ρ u (diff ρ u X)]
  · intro X
    rw [diff_square_apply]
    exact diff_square_zero_of_image ρ (u*u) H X

set_option maxHeartbeats 1000000 in
/-- A nonzero cyclic or Klein four norm certificate exists in the image.

The matrix-entry calculations and operator identities are given below.
In the cyclic case set g = u², h = u. The matrix of ρ(u) is ut(a,b,c).
The norm of E(2,0) has (0,1) entry a²b; the norm of E(2,1) has
(0,1) entry 0 and (0,2) entry ab². These give `TwoImages`.
In the row case put D = a(g)c(h)+c(g)a(h). Norm E(2,0) = D E(0,1)
and norm E(1,0) = D E(0,2).
In the column case put D = b(g)c(h)+c(g)b(h). Norm E(2,0) = D E(1,2)
and norm E(2,1) = D E(0,2).
In the row/column cases A²=B²=0 and AB=BA. In the cyclic case
A=(Ad u - 1)², B=Ad u - 1 and B⁴=0, so the same conditions hold.
Each formula is a polynomial identity in characteristic 2.
-/
lemma norm_certificate (ρ : G →* M3 k) (a b c : G → k)
    (hu : ∀ g, ρ g = ut (a g) (b g) (c g)) (hi : Indecomp ρ) :
    ∃ g h, NormConditions (diff ρ g) (diff ρ h) ∧
      TwoImages (normPair ρ g h) := by
  rcases subgroup_cases ρ a b c hu hi with hc | hr | hl
  · obtain ⟨u, hU⟩ := hc
    refine ⟨u*u,u,?_,?_⟩
    · apply norm_of_square
      rw [map_mul, hu u, ut_square, ut_square, zero_mul, ut_zero]
    · have hgu : ρ (u*u) = ut 0 0 (a u*b u) := by
        rw [map_mul, hu u, ut_square]
      have hn := fun X => norm_ut ρ (u*u) u 0 0 (a u*b u)
        (a u) (b u) (c u) hgu (hu u) X
      have ha : a u ≠ 0 := by intro H; exact hU (by simp [H])
      have hb : b u ≠ 0 := by intro H; exact hU (by simp [H])
      apply two_images_of_entries (normPair ρ (u*u) u) (E 2 0) (E 2 1) 0 1 0 2
      · rw [hn]
        have H : deltaUT (a u) (b u) (c u) (deltaUT 0 0 (a u*b u) (E 2 0)) 0 1
            = a u^2*b u := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact mul_ne_zero (pow_ne_zero _ ha) hb
      · rw [hn]
        simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
        simp [ut, E] <;> ring
      · rw [hn]
        have H : deltaUT (a u) (b u) (c u) (deltaUT 0 0 (a u*b u) (E 2 1)) 0 2
            = a u*b u^2 := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact mul_ne_zero ha (pow_ne_zero _ hb)
  · obtain ⟨hb,g,h,hD⟩ := hr
    have hg : ρ g = ut (a g) 0 (c g) := by simpa [hb g] using hu g
    have hh : ρ h = ut (a h) 0 (c h) := by simpa [hb h] using hu h
    have hn := fun X => norm_ut ρ g h (a g) 0 (c g) (a h) 0 (c h) hg hh X
    refine ⟨g,h,?_,?_⟩
    · apply norm_of_involutions
      · rw [hg, ut_square, mul_zero, ut_zero]
      · rw [hh, ut_square, mul_zero, ut_zero]
      · rw [hg, hh, ut_mul, ut_mul]
        simp [add_comm]
    · apply two_images_of_entries (normPair ρ g h) (E 2 0) (E 1 0) 0 1 0 2
      · rw [hn]
        have H : deltaUT (a h) 0 (c h) (deltaUT (a g) 0 (c g) (E 2 0)) 0 1
            = a g*c h+c g*a h := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact hD
      · rw [hn]
        simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
        simp [ut, E] <;>
          linear_combination (a g*a h) * (two_zero (k := k))
      · rw [hn]
        have H : deltaUT (a h) 0 (c h) (deltaUT (a g) 0 (c g) (E 1 0)) 0 2
            = a g*c h+c g*a h := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact hD
  · obtain ⟨ha,g,h,hD⟩ := hl
    have hg : ρ g = ut 0 (b g) (c g) := by simpa [ha g] using hu g
    have hh : ρ h = ut 0 (b h) (c h) := by simpa [ha h] using hu h
    have hn := fun X => norm_ut ρ g h 0 (b g) (c g) 0 (b h) (c h) hg hh X
    refine ⟨g,h,?_,?_⟩
    · apply norm_of_involutions
      · rw [hg, ut_square, zero_mul, ut_zero]
      · rw [hh, ut_square, zero_mul, ut_zero]
      · rw [hg, hh, ut_mul, ut_mul]
        simp [add_comm]
    · apply two_images_of_entries (normPair ρ g h) (E 2 0) (E 2 1) 1 2 0 2
      · rw [hn]
        have H : deltaUT 0 (b h) (c h) (deltaUT 0 (b g) (c g) (E 2 0)) 1 2
            = b g*c h+c g*b h := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact hD
      · rw [hn]
        simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
        simp [ut, E] <;>
          linear_combination (b g*b h) * (two_zero (k := k))
      · rw [hn]
        have H : deltaUT 0 (b h) (c h) (deltaUT 0 (b g) (c g) (E 2 1)) 0 2
            = b g*c h+c g*b h := by
          simp only [deltaUT, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
          simp [ut, E] <;> ring
        rw [H]
        exact hD

/-! ## Dimension estimates: replaces the projectivity/Krull–Schmidt step -/

section Rank
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

noncomputable def rnk (f : Module.End k V) : ℕ := Module.finrank k f.range

lemma rank_square_zero (A : Module.End k V) (hA : ∀ x, A (A x) = 0) :
    2 * rnk A ≤ Module.finrank k V := by
  have hle : A.range ≤ A.ker := by
    rintro y ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (hA x)
  have hdim := Submodule.finrank_mono hle
  have hr := A.finrank_range_add_finrank_ker
  unfold rnk
  omega

/-- Apply the square-zero inequality first to A, then to the restriction
of B to im A. Its image is linearly isomorphic to im (B ∘ A). -/
lemma rank_four_bound (A B : Module.End k V) (H : NormConditions A B) :
    4 * rnk (B.comp A) ≤ Module.finrank k V := by
  obtain ⟨hA,hcomm,hB⟩ := H
  let Br : Module.End k A.range :=
    { toFun := fun x => ⟨B x, by
        obtain ⟨y,hy⟩ := x.property
        refine ⟨B y,?_⟩
        rw [← hy, hcomm]⟩
      map_add' := by intro x y; apply Subtype.ext; exact B.map_add _ _
      map_smul' := by intro r x; apply Subtype.ext; exact B.map_smul _ _ }
  have hBr : ∀ x, Br (Br x) = 0 := by
    intro x
    apply Subtype.ext
    obtain ⟨y,hy⟩ := x.property
    change B (B (x : V)) = 0
    rw [← hy]
    exact hB y
  have h1 := rank_square_zero A hA
  have h2 := rank_square_zero Br hBr
  have he : rnk Br = rnk (B.comp A) := by
    let F : Br.range →ₗ[k] (B.comp A).range :=
      { toFun := fun x => ⟨((x : A.range) : V), by
          obtain ⟨y, hy⟩ := x.property
          obtain ⟨z, hz⟩ := y.property
          refine ⟨z, ?_⟩
          change B (A z) = ((x : A.range) : V)
          rw [hz, ← hy]
          rfl⟩
        map_add' := by intro x y; apply Subtype.ext; rfl
        map_smul' := by intro c x; apply Subtype.ext; rfl }
    have hinj : Function.Injective F := by
      intro x y Hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : (B.comp A).range => (z : V)) Hxy
    have hsurj : Function.Surjective F := by
      intro x
      obtain ⟨z, hz⟩ := x.property
      let y : A.range := ⟨A z, ⟨z, rfl⟩⟩
      refine ⟨⟨Br y, ⟨y, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact hz
    exact (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq
  rw [he] at h2
  unfold rnk at *
  omega

/-- Arithmetic at the end of the proof. If two rank estimates are
saturated jointly in dimension eight, each is saturated separately. -/
lemma saturated_split (dW dU rW rU : ℕ)
    (hd : dW+dU = 8) (hw : 4*rW ≤ dW) (hu : 4*rU ≤ dU)
    (hr : 2 ≤ rW+rU) : 4 ∣ dW := by
  have he : dW = 4*rW := by omega
  exact ⟨rW,he⟩
end Rank

/-! ## The main statement and remaining representation-theoretic bridges -/

section Main
variable {W U : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- An equivariant decomposition End(V) ≃ k ⊕ W ⊕ U, where k is trivial.
W is an arbitrary selected direct summand of the nontrivial part;
U collects the other summands. This is stronger than requiring W to be
indecomposable. -/
def IntertwinesSplit (ρ : G →* M3 k)
    (σ : G →* Module.End k W) (τ : G →* Module.End k U)
    (e : (k × (W × U)) ≃ₗ[k] M3 k) : Prop :=
  ∀ g x w u, conj ρ g (e (x,w,u)) = e (x,σ g w,τ g u)

lemma norm_transport {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (hf : Function.Injective f)
    (A B : Module.End k M) (C D : Module.End k N)
    (ha : ∀ x, C (f x) = f (A x)) (hb : ∀ x, D (f x) = f (B x))
    (H : NormConditions C D) : NormConditions A B := by
  obtain ⟨h1,h2,h3⟩ := H
  refine ⟨?_,?_,?_⟩
  · intro x
    apply hf
    rw [← ha, ← ha, h1, map_zero]
  · intro x
    apply hf
    rw [← hb, ← ha, ← ha, ← hb, h2]
  · intro x
    apply hf
    rw [← hb, ← hb, ← ha, h3, map_zero]

/-- A two-image norm certificate gives the target divisibility for ANY
such split. The norm is zero on k. On W and U it is the product of the
two restricted difference operators. Their ranks add to the rank of the
norm on End(V). Consequently their ranks sum to at least 2, whereas
rank_four_bound shows that their dimensions sum to at least four times
that rank sum. Their dimensions sum to 8. -/
lemma split_from_certificate (ρ : G →* M3 k)
    (σ : G →* Module.End k W) (τ : G →* Module.End k U)
    (e : (k × (W × U)) ≃ₗ[k] M3 k) (hs : IntertwinesSplit ρ σ τ e)
    (g h : G) (hc : NormConditions (diff ρ g) (diff ρ h))
    (hn : TwoImages (normPair ρ g h)) : 4 ∣ Module.finrank k W := by
  let AW : Module.End k W := σ g - LinearMap.id
  let BW : Module.End k W := σ h - LinearMap.id
  let AU : Module.End k U := τ g - LinearMap.id
  let BU : Module.End k U := τ h - LinearMap.id
  have hd : Module.finrank k W + Module.finrank k U = 8 := by
    have H := e.finrank_eq
    change Module.finrank k (k × (W × U)) = Module.finrank k (M3 k) at H
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at H
    have hm : Module.finrank k (M3 k) = 9 := by
      change Module.finrank k (Matrix (Fin 3) (Fin 3) k) = 9
      rw [Module.finrank_matrix]
      simp
    omega
  have hdiff (t : G) (x : k) (w : W) (u : U) :
      diff ρ t (e (x,w,u)) =
        e (0, σ t w - w, τ t u - u) := by
    change conj ρ t (e (x,w,u)) - e (x,w,u) = _
    rw [hs t x w u]
    calc
      e (x, σ t w, τ t u) - e (x,w,u) =
          e ((x, σ t w, τ t u) - (x,w,u)) :=
        (e.map_sub (x, σ t w, τ t u) (x,w,u)).symm
      _ = e (0, σ t w - w, τ t u - u) := by
        apply congrArg (fun p : k × (W × U) => e p)
        apply Prod.ext
        · exact sub_self x
        · rfl
  let fW : W →ₗ[k] M3 k :=
    { toFun := fun w => e (0,w,0)
      map_add' := by intro x y; rw [← e.map_add]; congr 1 <;> simp
      map_smul' := by intro c x; rw [← e.map_smul]; congr 1 <;> simp }
  let fU : U →ₗ[k] M3 k :=
    { toFun := fun u => e (0,0,u)
      map_add' := by intro x y; rw [← e.map_add]; congr 1 <;> simp
      map_smul' := by intro c x; rw [← e.map_smul]; congr 1 <;> simp }
  have fiW : Function.Injective fW := by
    intro x y H
    exact congrArg (fun p : k × (W × U) => p.2.1) (e.injective H)
  have fiU : Function.Injective fU := by
    intro x y H
    exact congrArg (fun p : k × (W × U) => p.2.2) (e.injective H)
  have hW : NormConditions AW BW := by
    apply norm_transport fW fiW AW BW (diff ρ g) (diff ρ h) _ _ hc
    · intro w
      change diff ρ g (e (0,w,0)) = e (0,AW w,0)
      simpa [AW] using hdiff g 0 w (0 : U)
    · intro w
      change diff ρ h (e (0,w,0)) = e (0,BW w,0)
      simpa [BW] using hdiff h 0 w (0 : U)
  have hU : NormConditions AU BU := by
    apply norm_transport fU fiU AU BU (diff ρ g) (diff ρ h) _ _ hc
    · intro u
      change diff ρ g (e (0,0,u)) = e (0,0,AU u)
      simpa [AU] using hdiff g 0 (0 : W) u
    · intro u
      change diff ρ h (e (0,0,u)) = e (0,0,BU u)
      simpa [BU] using hdiff h 0 (0 : W) u
  let R := (BW.comp AW).range × (BU.comp AU).range
  let q : R →ₗ[k] M3 k :=
    { toFun := fun p => e (0,p.1.val,p.2.val)
      map_add' := by
        intro x y
        rw [← e.map_add]
        exact congrArg (fun p : k × (W × U) => e p)
          (Prod.ext (by simp) (Prod.ext rfl rfl))
      map_smul' := by
        intro c x
        rw [← e.map_smul]
        exact congrArg (fun p : k × (W × U) => e p)
          (Prod.ext (by simp) (Prod.ext rfl rfl)) }
  have lift_norm (X : M3 k) : ∃ p : R, q p = normPair ρ g h X := by
    obtain ⟨⟨x,w,u⟩, rfl⟩ := e.surjective X
    refine ⟨(⟨BW (AW w), ⟨w,rfl⟩⟩, ⟨BU (AU u), ⟨u,rfl⟩⟩), ?_⟩
    change e (0,BW (AW w),BU (AU u)) = diff ρ h (diff ρ g (e (x,w,u)))
    rw [hdiff, hdiff] <;> rfl
  have hr : 2 ≤ rnk (BW.comp AW) + rnk (BU.comp AU) := by
    obtain ⟨X,Y,hXY⟩ := hn
    obtain ⟨p,hp⟩ := lift_norm X
    obtain ⟨r,hrr⟩ := lift_norm Y
    let L : (k × k) →ₗ[k] R :=
      { toFun := fun v => v.1 • p + v.2 • r
        map_add' := by intro x y; simp [add_smul] <;> abel
        map_smul' := by intro c x; simp [smul_add, smul_smul] }
    have hL : Function.Injective L := by
      intro v w H
      have H0 : L (v-w) = 0 := by rw [map_sub, H, sub_self]
      have Hq := congrArg (fun t : R => q t) H0
      change q ((v.1-w.1) • p + (v.2-w.2) • r) = q 0 at Hq
      rw [map_add, map_smul, map_smul, hp, hrr, map_zero] at Hq
      obtain ⟨h₁,h₂⟩ := hXY _ _ Hq
      exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
    have Hdim : Module.finrank k (k × k) ≤ Module.finrank k R := by
      exact LinearMap.finrank_le_finrank_of_injective hL
    simpa [R, rnk, Module.finrank_prod, Module.finrank_self] using Hdim
  exact saturated_split _ _ _ _ hd (rank_four_bound AW BW hW)
    (rank_four_bound AU BU hU) hr

/-- Strong Benson in dimension 3 for a representation already in
upper-unitriangular form. -/
theorem strongBenson3_upper (ρ : G →* M3 k) (a b c : G → k)
    (hu : ∀ g, ρ g = ut (a g) (b g) (c g)) (hi : Indecomp ρ)
    (σ : G →* Module.End k W) (τ : G →* Module.End k U)
    (e : (k × (W × U)) ≃ₗ[k] M3 k) (hs : IntertwinesSplit ρ σ τ e) :
    4 ∣ Module.finrank k W := by
  obtain ⟨g,h,hc,hn⟩ := norm_certificate ρ a b c hu hi
  exact split_from_certificate ρ σ τ e hs g h hc hn

/-- Conjugation by an invertible matrix, with its inverse supplied explicitly. -/
def basisRingEquiv (P Q : M3 k) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    M3 k ≃+* M3 k where
  toFun X := P * X * Q
  invFun X := Q * X * P
  left_inv X := by
    change Q * (P * X * Q) * P = X
    calc
      _ = (Q * P) * X * (Q * P) := by noncomm_ring
      _ = X := by rw [hQP, one_mul, mul_one]
  right_inv X := by
    change P * (Q * X * P) * Q = X
    calc
      _ = (P * Q) * X * (P * Q) := by noncomm_ring
      _ = X := by rw [hPQ, one_mul, mul_one]
  map_mul' X Y := by
    change P * (X * Y) * Q = (P * X * Q) * (P * Y * Q)
    calc
      _ = P * X * (1 : M3 k) * Y * Q := by rw [mul_one]; noncomm_ring
      _ = P * X * (Q * P) * Y * Q := by rw [hQP]
      _ = _ := by noncomm_ring
  map_add' X Y := by simp [mul_add, add_mul]

/-- The same conjugation, regarded as a linear equivalence. -/
def basisLinearEquiv (P Q : M3 k) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    M3 k ≃ₗ[k] M3 k where
  toLinearMap := sandwich P Q
  invFun := (basisRingEquiv P Q hPQ hQP).symm
  left_inv := (basisRingEquiv P Q hPQ hQP).left_inv
  right_inv := (basisRingEquiv P Q hPQ hQP).right_inv

/-- Transport the verified unitriangular theorem through a change of basis. -/
theorem strongBenson3_of_basis (ρ : G →* M3 k) (hi : Indecomp ρ)
    (σ : G →* Module.End k W) (τ : G →* Module.End k U)
    (e : (k × (W × U)) ≃ₗ[k] M3 k) (hs : IntertwinesSplit ρ σ τ e)
    (P Q : M3 k) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (a b c : G → k) (hu : ∀ g, P * ρ g * Q = ut (a g) (b g) (c g)) :
    4 ∣ Module.finrank k W := by
  let f := basisRingEquiv P Q hPQ hQP
  let L := basisLinearEquiv P Q hPQ hQP
  let ρ' : G →* M3 k := f.toMonoidHom.comp ρ
  have hf (X : M3 k) : L X = f X := rfl
  have hr (g : G) : ρ' g = f (ρ g) := rfl
  have hu' (g : G) : ρ' g = ut (a g) (b g) (c g) := hu g
  have hi' : Indecomp ρ' := by
    intro X hXX hX
    have hId : f.symm X * f.symm X = f.symm X := by
      rw [← map_mul, hXX]
    have hComm (g : G) : f.symm X * ρ g = ρ g * f.symm X := by
      apply f.injective
      simpa only [map_mul, RingEquiv.apply_symm_apply, ← hr] using hX g
    rcases hi (f.symm X) hId hComm with h0 | h1
    · left
      simpa using congrArg (fun Y : M3 k => f Y) h0
    · right
      simpa using congrArg (fun Y : M3 k => f Y) h1
  have hs' : IntertwinesSplit ρ' σ τ (e.trans L) := by
    intro g x w u
    change ρ' g * L (e (x,w,u)) * ρ' g⁻¹ = L (e (x,σ g w,τ g u))
    rw [hr, hr, hf, hf, ← map_mul, ← map_mul]
    exact congrArg (fun X : M3 k => f X) (hs g x w u)
  exact strongBenson3_upper ρ' a b c hu' hi' σ τ (e.trans L) hs'

/-! The fixed-vector step is independent of the dimension of the module.
Even over an infinite field, the F₂-span of a finite orbit is finite. -/
section FixedVector
variable {T : Type*} [AddCommGroup T] [Module k T]

lemma common_fixed_vector [Finite G] [Nontrivial T]
    (hG : IsPGroup 2 G) (r : G →* Module.End k T) :
    ∃ v : T, v ≠ 0 ∧ ∀ g, r g v = v := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Algebra (ZMod 2) k := ZMod.algebra k 2
  letI : Module (ZMod 2) T := Module.restrictScalars (ZMod 2) k T
  letI : IsScalarTower (ZMod 2) k T := IsScalarTower.restrictScalars (ZMod 2) k T
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  let A : Set T := Set.range (fun g : G => r g v)
  let S : Submodule (ZMod 2) T := Submodule.span (ZMod 2) A
  have hA : A.Finite := Set.finite_range _
  letI : Module.Finite (ZMod 2) S := Module.Finite.span_of_finite (ZMod 2) hA
  have hvS : v ∈ S := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hstable (g : G) : S ≤ S.comap ((r g).restrictScalars (ZMod 2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change r g (r h v) ∈ S
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g*h, rfl⟩
  letI : MulAction G S :=
    { smul := fun g x => ⟨r g x.val, hstable g x.property⟩
      one_smul := by
        intro x
        apply Subtype.ext
        change r 1 x.val = x.val
        simp
      mul_smul := by
        intro g h x
        apply Subtype.ext
        change r (g*h) x.val = r g (r h x.val)
        rw [map_mul, Module.End.mul_apply] }
  letI : Fintype S := Module.fintypeOfFintype (IsNoetherian.finsetBasis (ZMod 2) S)
  have hpos : 0 < Module.finrank (ZMod 2) S := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨v,hvS⟩, ?_⟩
    intro H
    exact hv (congrArg (fun x : S => x.val) H)
  have hcard : 2 ∣ Nat.card S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    have hc : Nat.card (ZMod 2) = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hc]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hn, pow_succ]
    exact ⟨2^n, Nat.mul_comm _ _⟩
  have hzero : (0 : S) ∈ MulAction.fixedPoints G S := by
    intro g
    apply Subtype.ext
    change r g 0 = 0
    exact map_zero _
  obtain ⟨w, hw, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hcard hzero
  refine ⟨w.val, ?_, ?_⟩
  · intro H
    apply hne
    apply Subtype.ext
    exact H.symm
  · intro g
    exact congrArg (fun x : S => x.val) (hw g)

/-- The action induced on a quotient by an invariant submodule. -/
def quotientRepresentation (r : G →* Module.End k T) (L : Submodule k T)
    (hL : ∀ g, L ≤ L.comap (r g)) : G →* Module.End k (T ⧸ L) where
  toFun g := L.mapQ L (r g) (hL g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (r 1 v) = L.mkQ v
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (r (g*h) v) = L.mkQ (r g (r h v))
    rw [map_mul, Module.End.mul_apply]

lemma fixed_line_invariant (r : G →* Module.End k T) (v : T)
    (hv : ∀ g, r g v = v) (g : G) :
    k ∙ v ≤ (k ∙ v).comap (r g) := by
  apply Submodule.span_le.mpr
  intro x hx
  have H : x = v := Set.mem_singleton_iff.mp hx
  subst x
  change r g v ∈ k ∙ v
  rw [hv]
  exact Submodule.subset_span (Set.mem_singleton v)

end FixedVector

set_option maxHeartbeats 1500000 in
/-- A finite 2-group in characteristic 2 admits a basis with
upper-unitriangular matrices. No assumption of faithfulness,
indecomposability or algebraic closure is needed. -/
lemma common_unitriangular_basis [Finite G] (hG : ∃ n : ℕ, Nat.card G = 2^n)
    (ρ : G →* M3 k) :
    ∃ (P Q : M3 k) (a b c : G → k),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ g, P * ρ g * Q = ut (a g) (b g) (c g)) := by
  classical
  obtain ⟨n, hn⟩ := hG
  have hp : IsPGroup 2 G := IsPGroup.of_card hn
  let r : G →* Module.End k (Fin 3 → k) :=
    (Matrix.toLinAlgEquiv' (R := k) (n := Fin 3)).toMonoidHom.comp ρ
  obtain ⟨v, hv, hfix⟩ := common_fixed_vector hp r
  let L : Submodule k (Fin 3 → k) := k ∙ v
  let rq := quotientRepresentation r L (fixed_line_invariant r v hfix)
  -- The dimensions of the two successive quotients are 2 and 1.
  have hdim : Module.finrank k (Fin 3 → k) = 3 := by simp
  have hLdim : Module.finrank k L = 1 := finrank_span_singleton hv
  have hqdim : Module.finrank k ((Fin 3 → k) ⧸ L) = 2 := by
    have H := L.finrank_quotient_add_finrank
    omega
  letI : Nontrivial ((Fin 3 → k) ⧸ L) :=
    Module.nontrivial_of_finrank_pos (by rw [hqdim]; decide)
  obtain ⟨wq, hwq0, hwqfix⟩ := common_fixed_vector hp rq
  obtain ⟨w, hw⟩ := L.mkQ_surjective wq
  let N : Submodule k ((Fin 3 → k) ⧸ L) := k ∙ wq
  let rr := quotientRepresentation rq N (fixed_line_invariant rq wq hwqfix)
  have hNdim : Module.finrank k N = 1 := finrank_span_singleton hwq0
  have hrrdim : Module.finrank k (((Fin 3 → k) ⧸ L) ⧸ N) = 1 := by
    have H := N.finrank_quotient_add_finrank
    omega
  letI : Nontrivial (((Fin 3 → k) ⧸ L) ⧸ N) :=
    Module.nontrivial_of_finrank_pos (by rw [hrrdim]; decide)
  obtain ⟨zqq, hzqq0, hzqqfix⟩ := common_fixed_vector hp rr
  obtain ⟨zq, hzq⟩ := N.mkQ_surjective zqq
  obtain ⟨z, hz⟩ := L.mkQ_surjective zq
  have hLv : L.mkQ v = 0 := by
    exact (Submodule.Quotient.mk_eq_zero L).2 (Submodule.subset_span (Set.mem_singleton v))
  have hNw : N.mkQ wq = 0 := by
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span (Set.mem_singleton wq))
  -- The three lifted vectors are independent, by applying the two quotient maps.
  let f : Fin 3 → (Fin 3 → k) := ![v, w, z]
  have hli : LinearIndependent k f := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd i
    have H : d 0 • v + d 1 • w + d 2 • z = 0 := by
      simpa [f, Fin.sum_univ_three] using hd
    have Hq := congrArg (fun x => L.mkQ x) H
    have Hq' : d 1 • wq + d 2 • zq = 0 := by
      simpa only [map_add, map_smul, map_zero, hLv, hw, hz, smul_zero, zero_add] using Hq
    have Hqq := congrArg (fun x => N.mkQ x) Hq'
    have H2 : d 2 • zqq = 0 := by
      simpa only [map_add, map_smul, map_zero, hNw, hzq, smul_zero, zero_add] using Hqq
    have hd2 : d 2 = 0 := (smul_eq_zero.mp H2).resolve_right hzqq0
    have H1 : d 1 • wq = 0 := by simpa [hd2] using Hq'
    have hd1 : d 1 = 0 := (smul_eq_zero.mp H1).resolve_right hwq0
    have H0 : d 0 • v = 0 := by simpa [hd1, hd2] using H
    have hd0 : d 0 = 0 := (smul_eq_zero.mp H0).resolve_right hv
    fin_cases i <;> assumption
  -- Write the action on the lifted vectors in triangular form.
  have hex2 (g : G) : ∃ a : k, r g w = a • v + w := by
    have H : L.mkQ (r g w) = L.mkQ w := by
      have H' := hwqfix g
      rw [← hw] at H'
      exact H'
    have H0 : L.mkQ (r g w - w) = 0 := by rw [map_sub, H, sub_self]
    have Hmem : r g w - w ∈ L := (Submodule.Quotient.mk_eq_zero L).1 H0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp Hmem
    exact ⟨a, sub_eq_iff_eq_add.mp ha.symm⟩
  choose a ha using hex2
  have hex3q (g : G) : ∃ b : k, L.mkQ (r g z - z) = b • wq := by
    have H : N.mkQ (L.mkQ (r g z)) = N.mkQ (L.mkQ z) := by
      have H' := hzqqfix g
      rw [← hzq, ← hz] at H'
      exact H'
    have H0 : N.mkQ (L.mkQ (r g z - z)) = 0 := by rw [map_sub, map_sub, H, sub_self]
    have Hmem : L.mkQ (r g z - z) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 H0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp Hmem
    exact ⟨b, hb.symm⟩
  choose b hb using hex3q
  have hex3 (g : G) : ∃ c : k, r g z = c • v + b g • w + z := by
    have H0 : L.mkQ (r g z - z - b g • w) = 0 := by
      rw [map_sub, hb, map_smul, hw, sub_self]
    have Hmem : r g z - z - b g • w ∈ L := (Submodule.Quotient.mk_eq_zero L).1 H0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp Hmem
    have H := sub_eq_iff_eq_add.mp hc.symm
    exact ⟨c, sub_eq_iff_eq_add.mp H⟩
  choose c hc using hex3
  -- Construct the coordinate change and its inverse from the basis.
  let B : Module.Basis (Fin 3) k (Fin 3 → k) := basisOfPiSpaceOfLinearIndependent hli
  have hB (j : Fin 3) : B j = f j := by
    exact congrFun (coe_basisOfPiSpaceOfLinearIndependent hli) j
  have hB0 : B 0 = v := hB 0
  have hB1 : B 1 = w := hB 1
  have hB2 : B 2 = z := hB 2
  let F := Matrix.toLinAlgEquiv' (R := k) (n := Fin 3)
  let P : M3 k := F.symm B.equivFun.toLinearMap
  let Q : M3 k := F.symm B.equivFun.symm.toLinearMap
  have hP : F P = B.equivFun.toLinearMap := F.apply_symm_apply _
  have hQ : F Q = B.equivFun.symm.toLinearMap := F.apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply F.injective
    rw [map_mul, hP, hQ, map_one]
    apply LinearMap.ext
    intro x
    exact B.equivFun.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply F.injective
    rw [map_mul, hP, hQ, map_one]
    apply LinearMap.ext
    intro x
    exact B.equivFun.symm_apply_apply x
  refine ⟨P,Q,a,b,c,hPQ,hQP,?_⟩
  intro g
  have hsingle (j : Fin 3) : B.equivFun.symm (Pi.single j 1) = B j := by
    apply B.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    by_cases H : j = i
    · subst i; simp
    · simp [Pi.single_apply, Module.Basis.equivFun_self, H, Ne.symm H]
  have hentry (M : M3 k) (i j : Fin 3) : M i j = F M (Pi.single j 1) i := by
    change M i j = Matrix.toLin' M (Pi.single j 1) i
    rw [← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin']
  have hcol (i j : Fin 3) : (P * ρ g * Q) i j = B.equivFun (r g (B j)) i := by
    rw [hentry (P * ρ g * Q) i j]
    rw [map_mul, map_mul, hP, hQ]
    change B.equivFun (r g (B.equivFun.symm (Pi.single j 1))) i = _
    rw [hsingle]
  have hcol0 : r g (B 0) = B 0 := by rw [hB0, hfix]
  have hcol1 : r g (B 1) = a g • B 0 + B 1 := by rw [hB0, hB1, ha]
  have hcol2 : r g (B 2) = c g • B 0 + b g • B 1 + B 2 := by
    rw [hB0, hB1, hB2, hc]
  ext i j
  rw [hcol]
  fin_cases i <;> fin_cases j <;>
    simp [hcol0, hcol1, hcol2, ut, Module.Basis.equivFun_self]

/-- The general, basis-independent matrix version for finite 2-groups.
`ρ` is a monoid hom into matrices; since G is a group its values are
necessarily invertible. No injectivity of ρ is assumed.

To obtain the usual tensor-product statement, use the canonical
V ⊗ V* ≃ End(V), equivariant for conjugation. The trivial factor splits
by the trace because tr(I)=3=1 in characteristic two. For every summand
W of the complement, take U to be the sum of all the remaining ones.
-/
theorem strongBenson3 [Finite G] (hG : ∃ n : ℕ, Nat.card G = 2^n)
    (ρ : G →* M3 k) (hi : Indecomp ρ)
    (σ : G →* Module.End k W) (τ : G →* Module.End k U)
    (e : (k × (W × U)) ≃ₗ[k] M3 k) (hs : IntertwinesSplit ρ σ τ e) :
    4 ∣ Module.finrank k W := by
  obtain ⟨P,Q,a,b,c,hPQ,hQP,hu⟩ := common_unitriangular_basis hG ρ
  exact strongBenson3_of_basis ρ hi σ τ e hs P Q hPQ hQP a b c hu

end Main

#print axioms strongBenson3_upper
#print axioms strongBenson3_of_basis
#print axioms common_fixed_vector
#print axioms quotientRepresentation
#print axioms fixed_line_invariant
#print axioms common_unitriangular_basis
#print axioms strongBenson3

end StrongBenson3
