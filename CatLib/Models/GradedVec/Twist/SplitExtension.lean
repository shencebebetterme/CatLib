/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:22:42 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ForgetQuadratic

/-! # Split Lagrangian extensions and quadratic forms modulo diagonals -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle Multiplicative
open scoped Classical
attribute [local instance] rootableByUnitsOfIsAlgClosed
universe u
variable {B k : Type u} [CommGroup B] [Field k] [Finite B] {β γ : B → B → B → kˣ}
namespace AbelianThreeCocycle

/-- A braiding gives a multiplicative section of the central degree map. -/
def Laws.sectionHom {c : B → B → kˣ} (v : Laws β c) : B →* CentralLine v.pentagon := by
  let f (x : B) : CentralLine v.pentagon := ⟨x,c x,fun _ => mul_comm _ _,by
    intro y z
    rw [doubleTheta,rightConjugation_of_commute (mul_comm x (y*z)),
      rightConjugation_of_commute (mul_comm x y)]
    apply Additive.ofMul.injective
    have a := congrArg Additive.ofMul (v.hexagon_right x y z)
    simp only [ofMul_mul,ofMul_div] at a ⊢
    linear_combination (norm := abel) -a⟩
  refine MonoidHom.mk' f (fun x y => CentralLine.ext (CentralLine.z_mul (f x) (f y)).symm ?_)
  funext z
  rw [CentralLine.c_mul]
  change c (x*y) z = conjugationCochain β z x y * (c x z * c y z)
  rw [conjugationCochain,rightConjugation_of_commute (mul_comm x z),
    rightConjugation_of_commute (mul_comm y z)]
  apply Additive.ofMul.injective
  have a := congrArg Additive.ofMul (v.hexagon_left x y z)
  simp only [ofMul_mul,ofMul_inv,ofMul_div] at a ⊢
  linear_combination (norm := abel) a

omit [Finite B] in
theorem Laws.soft {c : B → B → kˣ} (v : Laws β c) : IsSoft β :=
  fun x => ⟨c x,(v.sectionHom x).law⟩

variable [IsAlgClosed k]

def underlyingClass (v : cocycles B kˣ) : ScalarH3.soft B kˣ :=
  let h : Laws v.val.1 v.val.2 := v.property
  ⟨ofAdd h.pentagon.cohomologyClass,(ScalarH3.mem_soft h.pentagon).mpr h.soft⟩

theorem underlyingClass_eq (v w : cocycles B kˣ)
    (d : ∀ x, v.val.2 x x = w.val.2 x x) : underlyingClass v = underlyingClass w := by
  obtain ⟨j,e⟩ := exists_boundary (v/w) (fun x => div_eq_one.mpr (d x))
  have h := Laws.pentagon v.property
  have g := Laws.pentagon w.property
  apply Subtype.ext
  apply congrArg ofAdd
  apply (h.cohomologyClass_eq_iff g).mpr
  refine ⟨j,fun x y z => ?_⟩
  have a : associatorCoboundary j x y z = v.val.1 x y z / w.val.1 x y z :=
    congrArg (fun u : cocycles B kˣ => u.val.1 x y z) e
  rw [a,mul_div_cancel]

def forgetBraiding (q : quadraticForms B kˣ) : ScalarH3.soft B kˣ :=
  underlyingClass (exists_cocycle q).choose

theorem forgetBraiding_apply (v : cocycles B kˣ) :
    forgetBraiding (diagonal B kˣ v) = underlyingClass v :=
  underlyingClass_eq _ _ (exists_cocycle (diagonal B kˣ v)).choose_spec

theorem forgetBraiding_mul (q r : quadraticForms B kˣ) :
    forgetBraiding (q*r) = forgetBraiding q * forgetBraiding r := by
  obtain ⟨v,h⟩ := exists_cocycle q
  obtain ⟨w,g⟩ := exists_cocycle r
  rw [← show diagonal B kˣ v = q from Subtype.ext (funext h),
    ← show diagonal B kˣ w = r from Subtype.ext (funext g),← map_mul,
    forgetBraiding_apply,forgetBraiding_apply,forgetBraiding_apply]
  exact Subtype.ext (congrArg ofAdd ((Laws.pentagon v.property).cohomologyClass_mul_pair
    (Laws.pentagon w.property)))

def bicharacterTrace (k B : Type u) [Field k] [CommGroup B] :
    (B →* B →* kˣ) →* quadraticForms B kˣ :=
  MonoidHom.mk' (fun b => diagonal B kˣ (ofBicharacter b)) (fun _ _ => rfl)

theorem forgetBraiding_one_iff (q : quadraticForms B kˣ) :
    forgetBraiding q = 1 ↔ q ∈ (bicharacterTrace k B).range := by
  constructor
  · intro eq
    obtain ⟨v,h⟩ := exists_cocycle q
    rw [← show diagonal B kˣ v = q from Subtype.ext (funext h),forgetBraiding_apply] at eq
    have hx : IsAssociatorCocycle (1 : B → B → B → kˣ) := by intro a b c d; simp
    have e : (Laws.pentagon v.property).cohomologyClass = hx.cohomologyClass :=
      (congrArg (fun a : ScalarH3.soft B kˣ => a.val.toAdd) eq).trans (cohomologyClass_one hx).symm
    obtain ⟨j,t⟩ := ((Laws.pentagon v.property).cohomologyClass_eq_iff hx).mp e
    let w := v / boundary B kˣ j
    have u (x y z : B) : w.val.1 x y z = 1 := by
      change v.val.1 x y z / associatorCoboundary j x y z = 1
      rw [t x y z]
      simp
    have a : Laws w.val.1 w.val.2 := w.property
    let b : B →* B →* kˣ :=
      MonoidHom.mk' (fun x => MonoidHom.mk' (w.val.2 x) (fun y z => by
        simpa [u,mul_comm] using a.hexagon_right x y z))
        (fun x y => MonoidHom.ext fun z => by simpa [u] using a.hexagon_left x y z)
    refine ⟨b,Subtype.ext (funext fun x => ?_)⟩
    change v.val.2 x x / (j x x / j x x) = q.val x
    rw [div_self',div_one,h]
  · rintro ⟨b,rfl⟩
    change forgetBraiding (diagonal B kˣ (ofBicharacter b)) = 1
    rw [forgetBraiding_apply]
    exact Subtype.ext (congrArg ofAdd (cohomologyClass_one
      (Laws.pentagon (ofBicharacter b).property)))

end AbelianThreeCocycle
end CatLib
