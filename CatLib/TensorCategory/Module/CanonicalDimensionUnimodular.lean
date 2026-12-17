/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:06:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.UnimodularFrobenius
public import CatLib.TensorCategory.Module.CanonicalDimensionInterpolation
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Frobenius structures for the canonical algebra of a multifusion category

The unit may decompose. Taking a functional that equals one on the identity
of each simple summand gives a perfect composition pairing with the unit.
This supplies unimodularity before imposing any separability condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom MonObj
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Form
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- Compose two maps on either side of an object and apply a linear functional. -/
private def form {U : C} (t : Module.Dual k (U ⟶ U)) (P : C) :
    (P ⟶ U) →ₗ[k] Module.Dual k (U ⟶ P) where
  toFun g := t.comp (Linear.rightComp k U g)
  map_add' f g := by ext x; simp
  map_smul' a g := by ext x; simp

/-- Diagonal matrix entries define a functional on a finite semisimple object. -/
private theorem exists_diagonal_form {U : C} (ss : IsFiniteSemisimple U) :
    ∃ (t : Module.Dual k (U ⟶ U)) (n : ℕ) (V : Fin n → C) (_ : ∀ i, Simple (V i))
      (e : U ≅ ⨁ V) (l : ∀ i, Module.Dual k (V i ⟶ V i)),
        (∀ i, l i (𝟙 _) = 1) ∧
        (∀ i (p : V i ⟶ U), t (e.hom ≫ biproduct.π V i ≫ p) = l i (p ≫ e.hom ≫ biproduct.π V i)) ∧
        ∀ i (q : U ⟶ V i), t (q ≫ biproduct.ι V i ≫ e.inv) = l i (biproduct.ι V i ≫ e.inv ≫ q) := by
  classical
  obtain ⟨n,V,sim,⟨e⟩⟩ := ss
  let (i : Fin n) := sim i
  choose l hl using fun i => Module.Projective.exists_dual_eq_one k (id_nonzero (V i))
  let t := ∑ i, (l i).comp ((Linear.rightComp k (V i) (e.hom ≫ biproduct.π V i)).comp
    (Linear.leftComp k U (biproduct.ι V i ≫ e.inv)))
  refine ⟨t,n,V,sim,e,l,hl,?_,?_⟩
  all_goals intro j f
  all_goals simp only [t, LinearMap.sum_apply, LinearMap.comp_apply, Linear.rightComp_apply,
    Linear.leftComp_apply, Category.assoc, Iso.inv_hom_id_assoc]
  all_goals rw [Finset.sum_eq_single j]
  all_goals simp
  all_goals intro i ne
  · rw [biproduct.ι_π_ne_assoc V ne, zero_comp, map_zero]
  · simp [biproduct.ι_π_ne V (Ne.symm ne)]

end Form

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MultifusionCategory k C]

/-- Every multifusion category is unimodular in the projective-pairing sense,
over an arbitrary field. -/
theorem multifusion_unimodular : IsUnimodularMultitensorCategory k C := by
  classical
  let U := 𝟙_ C
  obtain ⟨t,n,V,sim,e,l,hl,row,col⟩ := exists_diagonal_form k (IsMultifusionCategory.semisimple (k := k) U)
  let (i : Fin n) := sim i
  let b (P : C) := form k t P
  have inj (P : C) : Function.Injective (b P) := by
    refine (injective_iff_map_eq_zero _).mpr fun g z => ?_
    by_contra ng
    obtain ⟨i, hi⟩ : ∃ i, g ≫ e.hom ≫ biproduct.π V i ≠ 0 := by
      by_contra! all
      apply ng
      apply (cancel_mono e.hom).mp
      apply biproduct.hom_ext
      simpa [Category.assoc] using all
    let u := g ≫ e.hom ≫ biproduct.π V i
    let : Epi u := epi_of_nonzero_to_simple hi
    let := (IsMultifusionCategory.semisimple (k := k) P).isSplitEpi u
    let x := e.hom ≫ biproduct.π V i ≫ section_ u
    have eq : t (x ≫ g) = 0 := LinearMap.congr_fun z x
    change t ((e.hom ≫ biproduct.π V i ≫ section_ u) ≫ g) = 0 at eq
    rw [Category.assoc, Category.assoc, row, Category.assoc, show section_ u ≫ g ≫
        e.hom ≫ biproduct.π V i = 𝟙 _ from IsSplitEpi.id u, hl] at eq
    exact one_ne_zero eq
  have right (P : C) : Function.Injective (b P).flip := by
    refine (injective_iff_map_eq_zero _).mpr fun a z => ?_
    by_contra na
    obtain ⟨i, hi⟩ : ∃ i, biproduct.ι V i ≫ e.inv ≫ a ≠ 0 := by
      by_contra! all
      apply na
      apply (cancel_epi e.inv).mp
      apply biproduct.hom_ext'
      simpa using all
    let v := biproduct.ι V i ≫ e.inv ≫ a
    let : Mono v := mono_of_nonzero_from_simple hi
    let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) (V i)
    let := injective_of_projective (V i)
    let r := Injective.factorThru (𝟙 _) v
    let g := r ≫ biproduct.ι V i ≫ e.inv
    have eq : t (a ≫ g) = 0 := LinearMap.congr_fun z g
    change t (a ≫ r ≫ biproduct.ι V i ≫ e.inv) = 0 at eq
    rw [← Category.assoc a r, col, ← Category.assoc e.inv a, ← Category.assoc _ _ r,
      show v ≫ r = 𝟙 _ from Injective.comp_factorThru _ _, hl] at eq
    exact one_ne_zero eq
  exact ⟨⟨fun P _ => LinearEquiv.ofBijective (b P) ⟨inj P, (b P).flip_injective_iff₂.mp (right P)⟩,
    fun f g a => congrArg t (Category.assoc a f g).symm⟩⟩

section Enveloping
universe u v w l
variable {k : Type l} [Field k] [Infinite k] {C : Type u} {E : Type w} [Category.{v} C]
  [Category.{v} E] [MultifusionCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (unit : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C))
  (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ HopfBimodule.envelopingProduct C ⋙ T.tensor.obj)
local notation "A" => HopfBimodule.envelopingAlgebra T e m

include unit in
/-- For the canonical algebra of a multifusion category over an infinite
field, the existence asserted in the revised 7.21.19 is equivalent to
separability of the canonical algebra. -/
theorem enveloping_normalized_iff_separable :
    (∃ d : ComonObj (A).X, @IsFrobeniusAlgebraObject E _ _ (A).X _ d ∧
      IsIso (d.comul ≫ μ[(A).X])) ↔ IsSeparableAlgebraObject (A).X := by
  constructor
  · rintro ⟨d,h,iso⟩
    let := d
    let : IsIso (ComonObj.comul (X := (A).X) ≫ μ[(A).X]) := iso
    exact separable_of_comul_mul_isIso (A) h
  · intro sep
    obtain ⟨c,h⟩ := HopfBimodule.envelopingAlgebra_frobenius T e unit
      (multifusion_unimodular (C := C) k) m
    exact exists_normalized_frobenius k _ sep c h

end Enveloping
end CatLib.CanonicalAlgebra
