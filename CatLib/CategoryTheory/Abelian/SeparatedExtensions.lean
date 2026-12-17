/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:45:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.UnitExtensionsSemisimple
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import CatLib.CategoryTheory.Abelian.SubquotientImage

/-! # Splitting extensions inside a prescribed family

A central operator with distinct scalars on the ends splits the sequence.
Once each pair in a family has vanishing first Ext, every finite-length
object with factors in that family is a direct sum of its members.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The action of the center separates the two ends of this extension. -/
theorem splitEpi_of_distinct_scalars {k : Type*} [Field k] [Linear k C]
    {X V Y : C} {i : Y ⟶ V} {p : V ⟶ X} {z : i ≫ p = 0}
    (h : (ShortComplex.mk i p z).ShortExact) (f : 𝟭 C ⟶ 𝟭 C)
    {a b : k} (hx : f.app X = a • 𝟙 X) (hy : f.app Y = b • 𝟙 Y) (hne : a ≠ b) :
    IsSplitEpi p := by
  have he : Epi p := h.epi_g
  let F : ∀ W : C, W ⟶ W := fun W => f.app W
  change F X = _ at hx
  change F Y = _ at hy
  have hi : i ≫ (F V - b • 𝟙 V) = 0 := by
    have e : i ≫ F V = F Y ≫ i := f.naturality i
    rw [Preadditive.comp_sub, e, hy, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, sub_self]
  obtain ⟨s,hs⟩ := h.exact.desc' _ hi
  change p ≫ s = F V - b • 𝟙 V at hs
  have e : F V ≫ p = p ≫ F X := (f.naturality p).symm
  refine ⟨⟨⟨(a-b)⁻¹ • s, (cancel_epi p).mp ?_⟩⟩⟩
  rw [← Category.assoc, Linear.comp_smul, hs, Linear.smul_comp, Preadditive.sub_comp,
    e, hx, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp,
    ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

namespace HasFiniteLength
variable {I : Type*} (L : I → C)

/-- Every simple constituent belongs to the given family. -/
def FactorsIn (X : C) : Prop :=
  ∀ (S : C) [Simple S], IsSubquotientOf S X → ∃ i, Nonempty (S ≅ L i)

theorem FactorsIn.subquotient {X Y : C} (h : FactorsIn L X) (e : IsSubquotientOf Y X) :
    FactorsIn L Y := fun S _ t => h S (t.trans e)

private theorem vanish [HasExt.{w} C] {X Y : C} [Simple X] (hX : ∃ i, Nonempty (X ≅ L i))
    (hY : HasFiniteLength Y) (s : FactorsIn L Y)
    (v : ∀ i j, Subsingleton (Ext.{w} (L i) (L j) 1)) :
    Subsingleton (Ext.{w} X Y 1) := by
  obtain ⟨i, ⟨e⟩⟩ := hX
  obtain ⟨t⟩ := hY
  induction t with
  | zero z =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    rw [← Ext.comp_mk₀_id x, z.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.comp_zero]
  | snoc S ex hs _ ih =>
    obtain ⟨j,⟨g⟩⟩ := s S.X₃ ⟨_, 𝟙 _, S.g, inferInstance, ex.epi_g⟩
    have := subsingleton_ext_of_iso e g (v i j)
    have := ih (s.subquotient L ⟨_, S.f, 𝟙 _, ex.mono_f, inferInstance⟩)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₂ X ex x (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Ext.zero_comp]

/-- Split all composition series whose simple factors belong to the family. -/
theorem decomposition_of_split {X : C} (hX : HasFiniteLength X) (s : FactorsIn L X)
    (split : ∀ a b {V : C} (i : L b ⟶ V) (p : V ⟶ L a) (z : i ≫ p = 0),
      (ShortComplex.mk i p z).ShortExact → IsSplitEpi p) :
    ∃ (n : ℕ) (a : Fin n → I), Nonempty (X ≅ ⨁ fun i => L (a i)) := by
  let := HasExt.standard C
  let P : ObjectProperty C := fun Y => ∃ a, Nonempty (Y ≅ L a)
  suffices d : ∃ (n : ℕ) (V : Fin n → C), (∀ i, P (V i)) ∧ Nonempty (X ≅ ⨁ V) by
    obtain ⟨n,V,hV,⟨e⟩⟩ := d
    choose a ha using hV
    exact ⟨n,a,⟨e ≪≫ biproduct.mapIso (fun i => (ha i).some)⟩⟩
  obtain ⟨t⟩ := hX
  induction t with
  | zero z =>
    let V : Fin 0 → C := Fin.elim0
    have h : IsZero (⨁ V) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun i => i.elim0
    exact ⟨0, V, fun i => i.elim0, ⟨z.iso h⟩⟩
  | snoc S ex hs series ih =>
    have hy := s.subquotient L ⟨_, S.f, 𝟙 _, ex.mono_f, inferInstance⟩
    have hx := s S.X₃ ⟨_, 𝟙 _, S.g, inferInstance, ex.epi_g⟩
    have := vanish L hx ⟨series⟩ hy
      (fun i j => subsingleton_ext_one_of_split _ _ (split i j))
    obtain ⟨sp⟩ := splitting_of_extClass_eq_zero ex (Subsingleton.elim _ _)
    exact exists_biproduct_of_biprod sp.isoBinaryBiproduct P (ih hy)
      ⟨1, fun _ => S.X₃, fun _ => hx, ⟨(biproductUniqueIso (fun _ : Fin 1 => S.X₃)).symm⟩⟩

end HasFiniteLength
end CatLib
