/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:16:39 +08:00
-/
module

public import CatLib.GroupTheory.HenselianPowerRoots
public import CatLib.TwoCategory.Structural.Rigidity.Torsion

/-! # Lifting pointed pentagonators and their monoidal comparisons

Suppose a coefficient quotient uniquely lifts prescribed roots of
degree the group order. A chosen lift of the norm's three-cochain
then gives a lift of an entire pentagon modification. Comparing
two such lifts with the same special fibre uses the same norm
argument in the kernel, where the relevant power map is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

variable {G H A B : Type*} [Group G] [Group H] [CommGroup A] [CommGroup B]
  {M : Model G A} {N : Model H A} {l : G →* H}

/-- Extension of scalars for pentagon modifications. -/
def mapModel (f : A →* B) (M : Model G A) : Model G B :=
  Model.twist (π := fun a b c d => f (M.scalar a b c d))
    (by intro a b c d e; simpa only [map_mul] using congrArg f (M.cocycle a b c d e))
    (by constructor <;> intros <;> simp [M.normalized.one_left,M.normalized.one_second,
      M.normalized.one_third,M.normalized.one_right])

@[simp] theorem mapModel_scalar (f : A →* B) (M : Model G A) (a b c d : G) :
    (mapModel f M).scalar a b c d = f (M.scalar a b c d) := rfl

/-- A change of coefficients preserves the monoidal comparison and its four-face law. -/
def mapGauge (f : A →* B) (F : Gauge M N l) : Gauge (mapModel f M) (mapModel f N) l :=
  Gauge.ofCochain (j := fun a b c => f (F.iso.scalar a b c))
    (by constructor <;> intros <;> simp [F.normalized.left,F.normalized.middle,F.normalized.right])
    fun a b c d => by simp only [mapModel_scalar,F.boundary a b c d,fourCoboundary,map_mul,map_div]

@[simp] theorem mapGauge_scalar (f : A →* B) (F : Gauge M N l) (a b c : G) :
    (mapGauge f F).iso.scalar a b c = f (F.iso.scalar a b c) := rfl

private theorem lift_unital {f : A →* B} (surj : Function.Surjective f)
    {j : G → G → G → B} (n : IsNormalizedAssociator j) :
    ∃ v : G → G → G → A, IsNormalizedAssociator v ∧ ∀ a b c, f (v a b c) = j a b c := by
  choose s hs using surj
  refine ⟨fun a b c => s (j a b c) / s 1,?_,by simp [hs]⟩
  constructor <;> intros <;> simp [n.left,n.middle,n.right]

variable [Fintype G] {f : A →* B}
  (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G))

include surj root in
/-- Lift the given pentagon modification exactly, including its unit constraints. -/
theorem lift_model (X : Model G B) : ∃ M : Model G A, mapModel f M = X := by
  obtain ⟨v,n,hv⟩ := lift_unital surj (normalized_norm X.normalized)
  have eq (a b c d) : f (fourCoboundary v a b c d) = X.scalar a b c d ^ Fintype.card G := by
    rw [X.cocycle.pow_card]
    simp only [fourCoboundary,map_div,map_mul,hv]
  choose π h p using fun a b c d => (root _ _ (eq a b c d)).exists
  have hp : IsFourCocycle π := by
    intro a b c d e
    apply root.ext
    · simp only [map_mul,h,X.cocycle a b c d e]
    · simp only [mul_pow,p,cocycle_fourCoboundary v a b c d e]
  have np : Normalized π := by
    have m := normalized_boundary n
    constructor <;> intros <;> apply root.ext <;>
      simp [h,p,X.normalized.one_left,X.normalized.one_second,X.normalized.one_third,
        X.normalized.one_right,m.one_left,m.one_second,m.one_third,m.one_right]
  refine ⟨Model.twist hp np,Model.ext ?_⟩
  rw [← pentagonator_coefficient X.pentagon]
  exact congrArg pentagonator (show (fun a b c d => f (π a b c d)) = X.scalar by
    funext a b c d; exact h a b c d)

include root in
/-- Equal reductions give a degree-preserving equivalence reducing to the identity. -/
theorem gauge_same_reduction {L : Model G A}
    (red : ∀ a b c d, f (M.scalar a b c d) = f (L.scalar a b c d)) :
    ∃ F : Gauge M L (MonoidHom.id G), ∀ a b c, f (F.iso.scalar a b c) = 1 := by
  let t (a b c d : G) := M.scalar a b c d / L.scalar a b c d
  have ht : IsFourCocycle t := by
    intro a b c d e
    simp only [t,div_mul_div_comm,M.cocycle a b c d e,L.cocycle a b c d e]
  have nt : Normalized t := by
    constructor <;> intros <;> simp [t,M.normalized.one_left,M.normalized.one_second,
      M.normalized.one_third,M.normalized.one_right,L.normalized.one_left,L.normalized.one_second,
      L.normalized.one_third,L.normalized.one_right]
  have one (a b c d) : f (t a b c d) = 1 := by simp [t,red]
  have eq (a b c) : f (fourNorm t a b c) = 1 ^ Fintype.card G := by
    simp [fourNorm,map_prod,one]
  choose j hj p using fun a b c => (root _ _ (eq a b c)).exists
  have n : IsNormalizedAssociator j := by
    have m := normalized_norm nt
    constructor <;> intros <;> apply root.ext <;> simp [hj,p,m.left,m.middle,m.right]
  refine ⟨Gauge.ofCochain n ?_,hj⟩
  intro a b c d
  have e : t a b c d = fourCoboundary j a b c d := by
    apply root.ext
    · simp [one,fourCoboundary,hj]
    · rw [ht.pow_card]
      simp only [fourCoboundary,div_pow,mul_pow,p]
  exact div_eq_iff_eq_mul'.mp e

include surj root in
/-- Every specified monoidal comparison in the quotient lifts along the
same group homomorphism, with precisely the prescribed reduction. -/
theorem lift_gauge (E : Gauge (mapModel f M) (mapModel f N) l) :
    ∃ F : Gauge M N l, mapGauge f F = E := by
  obtain ⟨v,n,hv⟩ := lift_unital surj E.normalized
  let X := Model.twist (cocycle_shift M.cocycle v) (normalized_shift M.normalized n)
  let Y := Model.twist (pullback_cocycle N.cocycle l) (N.normalized.pullback l)
  have red (a b c d : G) : f (X.scalar a b c d) = f (Y.scalar a b c d) := by
    change f (shift M.scalar v a b c d) = f (N.scalar (l a) (l b) (l c) (l d))
    have e := E.boundary a b c d
    simp only [mapModel_scalar] at e
    rw [shift,map_div,e]
    simp [fourCoboundary,hv]
  obtain ⟨w,hw⟩ := gauge_same_reduction root red
  let j (a b c : G) := w.iso.scalar a b c * v a b c
  have nj : IsNormalizedAssociator j := by
    constructor <;> intros <;> simp [j,n.left,n.middle,n.right,w.normalized.left,
      w.normalized.middle,w.normalized.right]
  refine ⟨Gauge.ofCochain nj ?_,Gauge.ext_scalar ?_⟩
  · intro a b c d
    have e : M.scalar a b c d / fourCoboundary v a b c d =
        N.scalar (l a) (l b) (l c) (l d) * fourCoboundary w.iso.scalar a b c d :=
      w.boundary a b c d
    rw [div_eq_iff_eq_mul.mp e,mul_assoc,show fourCoboundary j a b c d = _ from
      fourCoboundary_mul w.iso.scalar v a b c d]
  · funext a b c
    change f (j a b c) = E.iso.scalar a b c
    simp [j,hw,hv]

end CatLib.TwoCategory.Structural.Rigidity
