/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:55:32 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Criterion
public import CatLib.TensorCategory.Distinguished.Duality
public import CatLib.TensorCategory.ChevalleyCriterion
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Reversing the factors and detecting integrality, fusion and pointedness -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open MonoidalPreadditive
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual
namespace Exact
variable (a : Exact (k := k) i j)
include a

/-- Every simple has a factorization by simple objects. -/
theorem decompose (Z : B) [Simple Z] :
    ∃ (X : A) (Y : C) (_ : Simple X) (_ : Simple Y), Nonempty (Z ≅ i.obj X ⊗ j.obj Y) := by
  obtain ⟨p,hp⟩ := (orbit_iff a.disjoint a.exact _).mp (a.generate (SimpleClass.of Z))
  exact ⟨_,_,inferInstanceAs (Simple p.1.rep),inferInstanceAs (Simple p.2.rep),
    ⟨(SimpleClass.repOfIso Z).symm ≪≫ eqToIso (congrArg SimpleClass.rep hp.symm) ≪≫
      repIso a.disjoint a.exact p⟩⟩

/-- Remark 3.10. Exactness in the other order follows by dualizing
the action on left duals. -/
theorem reverse : Exact (k := k) j i := by
  have h : TwoSidedExact (k := k) j i := by
    intro Q q P p Z
    let := projective_leftDual Q
    let := projective_leftDual P
    let := a.exact (ᘁP) (ᘁQ) (ᘁZ)
    let u := rightDualIso (HasRightDual.exact (X := i.obj (ᘁP))) (mapExactPairing i (ᘁP) P)
    let v := rightDualIso (HasRightDual.exact (X := j.obj (ᘁQ))) (mapExactPairing j (ᘁQ) Q)
    let w := rightDualIso (HasRightDual.exact (X := (ᘁZ : B))) (HasLeftDual.exact (Y := Z))
    let e := rightDualTensorIso (i.obj (ᘁP) ⊗ (ᘁZ : B)) (j.obj (ᘁQ)) ≪≫
      tensorIso v (rightDualTensorIso _ _ ≪≫ tensorIso w u) ≪≫ (α_ _ _ _).symm
    exact Projective.of_iso e (projective_dual _)
  have d : Disjoint (k := k) j i := fun Z b c => a.disjoint Z c b
  apply (dimension_criterion d h).2.mpr
  rw [mul_comm]
  exact (dimension_criterion a.disjoint a.exact).2.mp a

theorem integral :
    (SimpleProjectiveCovers.choose k B).IsIntegral k ↔
    (SimpleProjectiveCovers.choose k A).IsIntegral k ∧
    (SimpleProjectiveCovers.choose k C).IsIntegral k := by
  constructor
  · intro b
    constructor
    · intro s
      let := IsTensorFunctor.simple_obj_of_full k i s.rep
      obtain ⟨n,e⟩ := b (SimpleClass.of (i.obj s.rep))
      change fpDim k _ = _ at e
      rw [fpDim_iso k (SimpleClass.repOfIso _),(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k] at e
      exact ⟨n,e⟩
    · intro s
      let := IsTensorFunctor.simple_obj_of_full k j s.rep
      obtain ⟨n,e⟩ := b (SimpleClass.of (j.obj s.rep))
      change fpDim k _ = _ at e
      rw [fpDim_iso k (SimpleClass.repOfIso _),(IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k] at e
      exact ⟨n,e⟩
  · rintro ⟨l,r⟩ s
    obtain ⟨p,rfl⟩ := (orbit_iff a.disjoint a.exact _).mp (a.generate s)
    obtain ⟨n,hn⟩ := l p.1
    obtain ⟨m,hm⟩ := r p.2
    change fpDim k _ = _ at hn hm
    refine ⟨n*m,?_⟩
    change fpDim k _ = _
    rw [fpDim_iso k (repIso a.disjoint a.exact p),fpDim_tensor,
      (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,hn,hm,Nat.cast_mul]

omit a in
theorem semisimple_image (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full] (X : A) :
    IsFiniteSemisimple (i.obj X) ↔ IsFiniteSemisimple X := by
  constructor
  · rintro ⟨n,V,s,⟨e⟩⟩
    have mem (r : Fin n) := IsTensorFunctor.essImage_of_mono k i (biproduct.ι V r ≫ e.inv)
    choose U h using mem
    let u (r) := (h r).some
    let := TensorFunctor.limits k (F := i)
    refine ⟨n,U,fun r => ?_,⟨i.preimageIso (e ≪≫ (biproduct.mapIso u).symm ≪≫ (i.mapBiproduct U).symm)⟩⟩
    let := s r
    let := Simple.of_iso (u r)
    exact i.simple_of_simple_obj _
  · rintro ⟨n,V,s,⟨e⟩⟩
    refine ⟨n,i.obj ∘ V,fun r => ?_,⟨i.mapIso e ≪≫ i.mapBiproduct V⟩⟩
    let := s r
    exact IsTensorFunctor.simple_obj_of_full k i (V r)

theorem fusion : IsFusionCategory k B ↔ IsFusionCategory k A ∧ IsFusionCategory k C := by
  constructor
  · intro b
    exact ⟨{ semisimple := fun X => (semisimple_image (k := k) i X).mp (b.semisimple _) },
      { semisimple := fun Y => (semisimple_image (k := k) j Y).mp (b.semisimple _) }⟩
  · rintro ⟨l,r⟩
    let := (projective_unit_iff_semisimple k).mpr l.semisimple
    let := (projective_unit_iff_semisimple k).mpr r.semisimple
    let e := tensorIso (Functor.Monoidal.εIso i).symm (Functor.Monoidal.εIso j).symm ≪≫ λ_ _
    let := Projective.of_iso e (a.exact.pair _ _)
    exact { semisimple := (projective_unit_iff_semisimple k).mp inferInstance }

omit a in
theorem reflect_pointed (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (b : IsPointedTensorCategory (C := B)) : IsPointedTensorCategory (C := A) := by
  intro X s
  let := mapExactPairing i X (Xᘁ)
  obtain ⟨_,_⟩ := (b _ (IsTensorFunctor.simple_obj_of_full k i X)).pairing_isIso (i.obj (Xᘁ))
  exact ⟨(Xᘁ : A),⟨i.preimageIso ((Functor.Monoidal.μIso i _ _).symm ≪≫
    (asIso (η_ (i.obj X) (i.obj (Xᘁ)))).symm ≪≫ Functor.Monoidal.εIso i)⟩,
    ⟨i.preimageIso ((Functor.Monoidal.μIso i _ _).symm ≪≫
      asIso (ε_ (i.obj X) (i.obj (Xᘁ))) ≪≫ Functor.Monoidal.εIso i)⟩⟩

theorem pointed : IsPointedTensorCategory (C := B) ↔
    IsPointedTensorCategory (C := A) ∧ IsPointedTensorCategory (C := C) := by
  refine ⟨fun b => ⟨reflect_pointed (k := k) i b,reflect_pointed (k := k) j b⟩,?_⟩
  rintro ⟨l,r⟩ Z s
  obtain ⟨X,Y,sx,sy,⟨e⟩⟩ := a.decompose Z
  exact (((l X sx).map i).tensor ((r Y sy).map j)).of_iso e.symm

omit a in
theorem reflect_chevalley (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    (b : HasChevalleyProperty (C := B)) : HasChevalleyProperty (C := A) := by
  apply hasChevalleyProperty_of_simple_tensor k
  intro X Y sx sy
  let := IsTensorFunctor.simple_obj_of_full k i X
  let := IsTensorFunctor.simple_obj_of_full k i Y
  apply (semisimple_image (k := k) i _).mp
  have ss := (hasChevalleyProperty_iff_simple_tensor k).mp b _ _ ‹Simple (i.obj X)› ‹Simple (i.obj Y)›
  exact ss.of_iso (Functor.Monoidal.μIso i X Y).symm

theorem semisimple_pair {X : A} {Y : C} (x : IsFiniteSemisimple X) (y : IsFiniteSemisimple Y) :
    IsFiniteSemisimple (i.obj X ⊗ j.obj Y) := by
  obtain ⟨m,U,s,⟨e⟩⟩ := x
  obtain ⟨n,V,t,⟨f⟩⟩ := y
  apply IsFiniteSemisimple.of_iso _
    (whiskerRightIso (i.mapIso e ≪≫ i.mapBiproduct U) (j.obj Y) ≪≫ rightDistributor _ _)
  refine IsFiniteSemisimple.biproduct _ fun r => ?_
  apply IsFiniteSemisimple.of_iso _
    (whiskerLeftIso (i.obj (U r)) (j.mapIso f ≪≫ j.mapBiproduct V) ≪≫ leftDistributor _ _)
  refine IsFiniteSemisimple.biproduct _ fun l => ?_
  let := s r
  let := t l
  let := simple_pair a.disjoint a.exact (U r) (V l)
  exact IsFiniteSemisimple.of_simple (i.obj (U r) ⊗ j.obj (V l))

/-- The middle pair is simple in the reversed factorization and so
admits a new factorization in the original order. -/
theorem chevalley : HasChevalleyProperty (C := B) ↔
    HasChevalleyProperty (C := A) ∧ HasChevalleyProperty (C := C) := by
  refine ⟨fun b => ⟨reflect_chevalley (k := k) i b,reflect_chevalley (k := k) j b⟩,?_⟩
  rintro ⟨l,r⟩
  apply hasChevalleyProperty_of_simple_tensor k
  intro Z W sz sw
  obtain ⟨X,Y,sx,sy,⟨e⟩⟩ := a.decompose Z
  obtain ⟨U,V,su,sv,⟨f⟩⟩ := a.decompose W
  let := simple_pair a.reverse.disjoint a.reverse.exact Y U
  obtain ⟨P,Q,sp,sq,⟨g⟩⟩ := a.decompose (j.obj Y ⊗ i.obj U)
  have x := (hasChevalleyProperty_iff_simple_tensor k).mp l _ _ sx sp
  have y := (hasChevalleyProperty_iff_simple_tensor k).mp r _ _ sq sv
  apply (a.semisimple_pair x y).of_iso
  exact tensorIso e f ≪≫ (α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _) (Iso.refl _) ≪≫
    tensorIso (tensorIso (Iso.refl _) g) (Iso.refl _) ≪≫
    tensorIso (α_ _ _ _).symm (Iso.refl _) ≪≫ α_ _ _ _ ≪≫
    tensorIso (Functor.Monoidal.μIso i X P) (Functor.Monoidal.μIso j Q V)

end Exact
end FiniteFactorization
end CatLib
