/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:52:20 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.TensorCategory.Module.DualRigidity
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Detecting equivalences by precomposition

For finite split semisimple categories, a linear endofunctor `J` is an
equivalence if precomposition with `J` is fully faithful on right-exact
linear endofunctors. The adjunction counit is invertible by descent of
the unit, and a fully faithful endofunctor permutes the finite set of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] {J : C ⥤ D} {G : D ⥤ C}
    (a : J ⊣ G)

/-- A natural section of the counit whose restriction to `J` is the unit
whiskered with `J` inverts the counit. Only faithfulness on endomorphisms
of the identity needs to be tested. -/
theorem isIso_counit_of_descended_unit (t : 𝟭 D ⟶ G ⋙ J)
    (ht : ∀ X, t.app (J.obj X) = J.map (a.unit.app X))
    (faith : ∀ s : 𝟭 D ⟶ 𝟭 D, (∀ X, s.app (J.obj X) = 𝟙 _) → s = 𝟙 _) :
    IsIso a.counit := by
  refine ⟨t, ?_, faith _ ?_⟩
  · ext Y
    have n : a.counit.app Y ≫ t.app Y =
        t.app (J.obj (G.obj Y)) ≫ J.map (G.map (a.counit.app Y)) := t.naturality (a.counit.app Y)
    change a.counit.app Y ≫ t.app Y = 𝟙 _
    rw [n, ht, ← J.map_comp, a.right_triangle_components]
    exact J.map_id _
  · intro X
    rw [NatTrans.comp_app, ht]
    exact a.left_triangle_components X

end

variable {k : Type*} [Field k] {X : Type*} [Category* X] [Abelian X] [Linear k X]
    [FiniteAbelianCategory k X] (ss : ∀ x : X, IsFiniteSemisimple x)
    (split : IsSplit k X)
attribute [local instance] Abelian.hasFiniteBiproducts

include ss split in
/-- A fully faithful linear additive endofunctor permutes the finitely
many simple classes and is therefore an equivalence. -/
theorem isEquivalence_of_fullyFaithful_endofunctor (G : X ⥤ X) [G.Linear k] [G.Additive]
    (ff : G.FullyFaithful) : G.IsEquivalence := by
  let : Finite (SimpleClass X) := FiniteAbelianCategory.finite_simples (k := k)
  let simpG (x : X) [Simple x] : Simple (G.obj x) := by
    apply (ss _).simple_of_scalar_end k
    refine ⟨?_, ?_⟩
    · intro r s h
      apply (split x).1
      apply End.ext
      apply ff.map_injective
      simpa [Algebra.algebraMap_eq_smul_one, Functor.map_smul] using congrArg End.asHom h
    · intro f
      obtain ⟨r,h⟩ := (split x).2 (End.of (ff.preimage f.asHom))
      refine ⟨r, End.ext ?_⟩
      have t := congrArg (fun a : End x => G.map a.asHom) h
      simpa [Algebra.algebraMap_eq_smul_one, Functor.map_smul, ff.map_preimage] using t
  let i (s : SimpleClass X) := SimpleClass.of (G.obj s.rep)
  have hi : Function.Injective i := by
    intro s t e
    obtain ⟨f⟩ := SimpleClass.of_eq_iff.mp e
    simpa using SimpleClass.of_eq_iff.mpr ⟨ff.preimageIso f⟩
  let e := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  exact SimpleClass.isEquivalence_of_simpleEquiv G e
    (fun s => (SimpleClass.repOfIso (G.obj s.rep)).symm) split ss ss

include ss split in
/-- Full faithfulness of precomposition on linear right-exact endofunctors
detects equivalences of a finite split semisimple category. -/
theorem isEquivalence_of_precomposition (J : X ⥤ X) (hJ : rightExactLinear k X X J)
    (lift : ∀ {F G : X ⥤ X}, rightExactLinear k X X F → rightExactLinear k X X G →
      ∀ a : J ⋙ F ⟶ J ⋙ G, ∃! t : F ⟶ G, Functor.whiskerLeft J t = a) :
    J.IsEquivalence := by
  let (x : X) : Projective x := projective_of_semisimple ss x
  let : PreservesFiniteColimits J := hJ.1
  let : J.Linear k := hJ.2
  let : J.Additive := rightExactFunctor_le_additiveFunctor _ _ _ hJ.1
  let : J.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k J
  let G := J.rightAdjoint
  let a : J ⊣ G := Adjunction.ofIsLeftAdjoint J
  let : G.IsRightAdjoint := a.isRightAdjoint
  let : G.Additive := leftExactFunctor_le_additiveFunctor _ _ G (inferInstanceAs (PreservesFiniteLimits G))
  let : G.Linear k := ModuleAdjunction.rightAdjoint_kLinear k a
  have I : rightExactLinear k X X (𝟭 X) :=
    ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 X)), inferInstance⟩
  have r : rightExactLinear k X X (G ⋙ J) :=
    rightExactLinear_comp k X (F := G) ⟨(exact_of_all_projective G).2, inferInstance⟩ hJ
  let u : J ⋙ 𝟭 X ⟶ J ⋙ G ⋙ J :=
    J.rightUnitor.hom ≫ J.leftUnitor.inv ≫ Functor.whiskerRight a.unit J ≫ (Functor.associator J G J).hom
  obtain ⟨t,ht,_⟩ := lift I r u
  have s (x : X) : t.app (J.obj x) = J.map (a.unit.app x) := by
    have e : t.app (J.obj x) = 𝟙 _ ≫ 𝟙 _ ≫ J.map (a.unit.app x) ≫ 𝟙 _ := NatTrans.congr_app ht x
    simpa using e
  have faith (v : 𝟭 X ⟶ 𝟭 X) (hv : ∀ x, v.app (J.obj x) = 𝟙 _) : v = 𝟙 _ :=
    (lift I I (𝟙 _)).unique (NatTrans.ext (funext hv)) rfl
  let := isIso_counit_of_descended_unit a t s faith
  let := isEquivalence_of_fullyFaithful_endofunctor ss split G a.fullyFaithfulROfIsIsoCounit
  let : (G ⋙ J).IsEquivalence := Functor.isEquivalence_of_iso (asIso a.counit).symm
  exact Functor.isEquivalence_of_comp_left G J

end CatLib
