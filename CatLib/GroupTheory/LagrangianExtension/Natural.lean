/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:42:37 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Pullback
public import CatLib.GroupTheory.LagrangianExtension.Exact

/-! # Changes of base for Lagrangian extensions, quadratic forms and underlying extensions -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt AbelianThreeCocycle Multiplicative
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]
attribute [local instance] rootableByUnitsOfIsAlgClosed
set_option backward.isDefEq.respectTransparency false
variable {β : B → B → B → kˣ}

def baseChange (f : A →* B) : Classes k B →* Classes k A :=
  (softEquiv k A).symm.toMonoidHom.comp
    ((ScalarH3.softMap f).comp (softEquiv k B).toMonoidHom)

theorem baseChange_eq (f : A →* B) (a : Classes k B) :
    softEquiv k A (baseChange f a) = ScalarH3.softMap f (softEquiv k B a) :=
  (softEquiv k A).apply_symm_apply _

theorem fromForms_natural (f : A →* B) (q : quadraticForms B kˣ) :
    baseChange f (fromForms k B q) = fromForms k A (pullForm f q) := by
  apply (softEquiv k A).injective
  rw [baseChange_eq,fromForms_eq,fromForms_eq]
  obtain ⟨v,d⟩ := exists_cocycle q
  rw [← show diagonal B kˣ v = q from Subtype.ext (funext d),
    show pullForm f (diagonal B kˣ v) = diagonal A kˣ (AbelianThreeCocycle.pull f v) from rfl,
    forgetBraiding_apply,forgetBraiding_apply]
  exact Subtype.ext (ScalarH3.softMap_eq f (Laws.pentagon v.property) rfl)

variable (f : A →* B) (h : IsAssociatorCocycle β) (n : IsNormalizedAssociator β) (s : IsSoft β)

theorem baseChange_lines :
    baseChange f (CentralLine.extension h n s).classOf =
      (CentralLine.extension (h.comap f) (n.comap f) (s.comap f)).classOf := by
  apply (softEquiv k A).injective
  rw [baseChange_eq]
  apply Subtype.ext
  refine (ScalarH3.softMap_eq f h ((CentralLine.extension h n s).invariant_eq
    (CentralLine.realizes h n s))).trans ?_
  exact ((CentralLine.extension _ _ _).invariant_eq (CentralLine.realizes _ _ _)).symm

omit [IsAlgClosed k] [CharZero k] [Finite B] [Finite A] in
def lineAt (x : A) (P : CentralLine h) (e : P.z = f x) : CentralLine (h.comap f) :=
  ⟨x,fun y => P.c (f y),fun y => mul_comm _ _,fun y z => by
    have t := P.law (f y) (f z)
    rw [doubleTheta,rightConjugation_of_commute (P.central _),
      rightConjugation_of_commute (P.central _),e] at t
    rw [doubleTheta,rightConjugation_of_commute (mul_comm x _),
      rightConjugation_of_commute (mul_comm x _),map_mul]
    exact t⟩

theorem ordinary_of_paired_sections (X : LagrangianExtension k B) (Y : LagrangianExtension k A)
    (r : X.underlying.Section) (t : Y.underlying.Section)
    (e : ∀ x y, polarization Y.form.q (t x) (t y) =
      polarization X.form.q (r (f x)) (r (f y))) :
    Y.ordinary = SelfDualExt.restrict f X.ordinary := by
  apply Subtype.ext
  rw [Y.ordinary_eq t,← restrict_apply f (X.ordinary_eq r).symm]
  apply congrArg
  apply Subtype.ext
  funext x y
  apply MonoidHom.ext
  intro z
  have a := (Y.paired t).mul x y z
  simp only [e,map_mul f] at a
  exact mul_right_cancel (a.symm.trans ((X.paired r).mul (f x) (f y) (f z)))

theorem ordinary_lines :
    (CentralLine.extension (h.comap f) (n.comap f) (s.comap f)).ordinary =
      SelfDualExt.restrict f (CentralLine.extension h n s).ordinary := by
  let X := CentralLine.extension h n s
  let Y := CentralLine.extension (h.comap f) (n.comap f) (s.comap f)
  let r := X.underlying.surjInvRightHom
  let P (x : B) : CentralLine h := r x
  have p (x : B) : (P x).z = x := X.degree_section r x
  let t : Y.underlying.Section := ⟨fun x => lineAt f h x (P (f x)) (p _),fun x => rfl⟩
  refine ordinary_of_paired_sections f X Y r t (fun x y => ?_)
  change polarization (CentralLine.form (h.comap f)).q _ _ =
    polarization (CentralLine.form h).q (P (f x)) (P (f y))
  rw [CentralLine.polar,CentralLine.polar,p,p]
  rfl

theorem forget_natural (a : Classes k B) :
    forget k A (baseChange f a) = SelfDualExt.restrict f (forget k B a) := by
  induction a using Quotient.inductionOn with | _ X =>
  have h := X.realizes.cocycle
  have n := X.realizes.normalized
  have s := X.realizes.soft X.surjective
  have e : X.classOf = (CentralLine.extension h n s).classOf :=
    Quotient.sound (X.equivalent_extension h n s X.realizes)
  change forget k A (baseChange f X.classOf) = SelfDualExt.restrict f (forget k B X.classOf)
  rw [e,baseChange_lines,forget_eq,forget_eq]
  exact ordinary_lines _ _ _ _

end CatLib.LagrangianExtension
