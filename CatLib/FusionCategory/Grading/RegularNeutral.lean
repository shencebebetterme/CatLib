/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularReassociation
public import CatLib.FusionCategory.Grading.Corrected

/-!
# Recognition of the neutral tensor category

Suppose the neutral product is a relative Deligne product of regular
bimodules and the reassociation commutes with the right action. Every
pentagon correction gives a neutral tensor equivalence. The proof uses
evaluation at the tensor unit, so the specified product can differ from
the ordinary tensor product by an arbitrary bimodule autoequivalence.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BalancedBifunctor
set_option backward.isDefEq.respectTransparency false
universe u

/-- Multiply a natural isomorphism by a unit of the coefficient field. -/
def scaleNatIso {k : Type*} [Field k] {M C : Type*} [Category* M] [Category* C]
    [Preadditive C] [Linear k C] {F G : M ⥤ C} (s : kˣ) (a : F ≅ G) : F ≅ G :=
  NatIso.ofComponents (fun X => ⟨s • a.hom.app X, s⁻¹ • a.inv.app X, by simp, by simp⟩)
    (fun f => by
      change F.map f ≫ (s • a.hom.app _) = (s • a.hom.app _) ≫ G.map f
      rw [Linear.comp_units_smul, Linear.units_smul_comp, a.hom.naturality])

variable {k G : Type u} [Field k] [Group G]
    {B H : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    [Category.{u} H] [Preadditive H] [Linear k H] {A : TensorReassociation H}
    {D : A.GradedStructure k G} (j : D.Correction)
    (Q : BimoduleTensorProduct.{u,u+1} k B B B B B B)
    (a : Q.tensor.obj.tripleLeft Q.tensor.obj ≅ Q.tensor.obj.tripleRight Q.tensor.obj)
    (h : Q.outer.RightCompatible a)

include h in
/-- Right compatibility is homogeneous of degree one in the reassociation. -/
theorem BimoduleTensorProduct.scale_rightCompatible (s : kˣ) :
    Q.outer.RightCompatible (scaleNatIso s a) := by
  intro X Y Z W
  have ev (t : B × B × B) : (scaleNatIso s a).hom.app t = s • a.hom.app t := rfl
  rw [ev, ev]
  have t : (s • a.hom.app (X,Y,Z)) ▷ W = s • (a.hom.app (X,Y,Z) ▷ W) :=
    (tensorRight W).map_units_smul s _
  erw [t, Linear.comp_units_smul, Linear.units_smul_comp, h X Y Z W]

variable {J : B ⥤ H} [J.Linear k] (n : ∀ X, D.grade (J.obj X) = 1)
    (p : (reassociation a).Comparison A J)

include n in
/-- Restricting `j • α` to a neutral product only uses `j 1 1 1`. -/
def BimoduleTensorProduct.correctedComparison :
    (reassociation (scaleNatIso (j.val 1 1 1) a)).Comparison (D.rescale j.val) J where
  μ := p.μ
  natural := p.natural
  assoc X Y Z := by
    change A.right (p.μ X Y).hom (J.obj Z) ≫ (p.μ _ Z).hom ≫
      J.map (j.val 1 1 1 • (reassociation a).α X Y Z) =
        (j.val (D.grade (J.obj X)) (D.grade (J.obj Y)) (D.grade (J.obj Z)) •
          A.α (J.obj X) (J.obj Y) (J.obj Z)) ≫ A.left (J.obj X) (p.μ Y Z).hom ≫
            (p.μ X _).hom
    rw [n, n, n, J.map_units_smul, Linear.comp_units_smul, Linear.comp_units_smul,
      Linear.units_smul_comp, p.assoc]

variable [J.Full] [J.Faithful] [J.Additive] (ex : ∀ X, D.grade X = 1 → J.essImage X)

/-- Every correction canonically identifies the corrected neutral product
with `B`. This construction does not require `j 1 1 1 = 1`. -/
def BimoduleTensorProduct.neutralTensor :
    (D.rescaled j.val).NeutralTensor B := by
  let R := Q.correctedComparison j a n p
  let b := scaleNatIso (j.val 1 1 1) a
  have t : (reassociation b).PentagonAt (𝟙_ B) := fun X Y Z =>
    R.pentagon X Y Z (𝟙_ B) (j.property _ _ _ _)
  let L := (Q.scale_rightCompatible a h (j.val 1 1 1)).comparison t
  let T := Q.toRelativeDeligneTensorProduct
  let M := BimoduleTensorProduct.regular.{u,u+1} (k := k) (C := B)
  have : T.tensor.obj.atUnit.IsEquivalence := T.atUnit_isEquivalence
    M.tensor.property
  let E := T.tensor.obj.atUnit.asEquivalence
  have : E.functor.Linear k := (T.tensor.property.1 (𝟙_ B)).2
  let := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts E.inverse
  have : E.inverse.Additive := E.inverse.additive_of_preservesBinaryBiproducts
  let I := L.inverse E.counitIso E.fullyFaithfulFunctor
  let U := I.comp R
  refine {
    base := E.inverse ⋙ J
    ff := Functor.FullyFaithful.ofFullyFaithful _
    neutral := fun X => n _
    exhaustive := ?_
    μ := U.μ
    natural := U.natural
    associativity := U.assoc }
  intro X hx
  obtain ⟨Y,⟨e⟩⟩ := ex X hx
  exact ⟨E.functor.obj Y, ⟨J.mapIso (E.unitIso.app Y).symm ≪≫ e⟩⟩

end CatLib
