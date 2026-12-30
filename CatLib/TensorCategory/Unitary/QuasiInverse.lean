/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:43:46 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Functor
public import CatLib.TensorCategory.Unitary.Coherence
public import CatLib.CategoryTheory.Dagger.Polar.Equivalence

/-! # Unitary monoidal quasi-inverses

A unitary monoidal functor which is an equivalence of underlying
categories admits a unitary monoidal quasi-inverse when the target
is a C*-category. The chosen forward functor is unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

section Transport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal]

/-- An isomorphism which is already monoidal transports the complete
strong monoidal structure, including the inverse structure maps. -/
theorem transport_eq [m : G.Monoidal] (i : F ≅ G) [i.hom.IsMonoidal] :
    transport i = m := by
  have u : (letI := transport i; εIso G) = εIso G := by
    apply Iso.ext
    exact NatTrans.IsMonoidal.unit (τ := i.hom)
  have t (X Y : C) : (letI := transport i; μIso G X Y) = μIso G X Y := by
    apply Iso.ext
    change (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y) = μ G X Y
    rw [NatTrans.IsMonoidal.tensor (τ := i.hom), ← Category.assoc, tensorHom_comp_tensorHom]
    simp
  exact Functor.Monoidal.ext (congrArg Iso.hom u)
    (funext fun X => funext fun Y => congrArg Iso.hom (t X Y)) (congrArg Iso.inv u)
    (funext fun X => funext fun Y => congrArg Iso.inv (t X Y))

variable [DaggerCategory C] [DaggerCategory D] [UnitaryMonoidalCategory D]

/-- A pointwise unitary natural isomorphism preserves unitarity
when transporting the tensor structure. -/
theorem IsUnitary.transport (h : IsUnitary F) (i : F ≅ G)
    (u : ∀ X, IsUnitaryIso (i.app X)) :
    letI := Functor.Monoidal.transport i
    IsUnitary G := by
  let := Functor.Monoidal.transport i
  have d (X : C) : dagger (i.hom.app X) = i.inv.app X := u X
  have e (X : C) : dagger (i.inv.app X) = i.hom.app X := (u X).symm
  refine ⟨?_,?_,?_⟩
  · intro X Y f
    have a {A B} (g : A ⟶ B) : G.map g = i.inv.app A ≫ F.map g ≫ i.hom.app B := by
      rw [i.hom.naturality]
      simp
    rw [a,a,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,d,e,h.map,Category.assoc]
  · rw [transport_ε,transport_η,DaggerCategory.dagger_comp,d,h.unit]
  · intro X Y
    rw [transport_μ,transport_δ,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,
      d,h.tensor,UnitaryMonoidalCategory.tensor_dagger,e,e,Category.assoc]

end Transport

/-- A faithful unitary postcomposition reflects unitarity. -/
theorem IsUnitary.of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E] {F : C ⥤ D} {G : D ⥤ E}
    [F.Monoidal] [G.Monoidal] [G.Faithful] (g : IsUnitary G) (h : IsUnitary (F ⋙ G)) :
    IsUnitary F := by
  refine ⟨?_,?_,?_⟩
  · intro X Y f
    apply G.map_injective
    rw [g.map]
    exact h.map f
  · have p := h.unit
    rw [comp_ε,comp_η,DaggerCategory.dagger_comp,g.unit,← g.map] at p
    exact G.map_injective ((cancel_mono (η G)).mp p)
  · intro X Y
    have p := h.tensor X Y
    rw [comp_μ,comp_δ,DaggerCategory.dagger_comp,g.tensor,← g.map] at p
    exact G.map_injective ((cancel_mono (δ G _ _)).mp p)

section Inverse

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [DaggerCategory C] [Preadditive D] [Linear ℂ D] [CStarCategory D]
    [UnitaryMonoidalCategory D]

/-- A unitary quasi-inverse with unitary monoidal unit and counit.
Only the target needs a C*-structure. -/
theorem IsUnitary.quasiInverse {F : C ⥤ D} [F.Monoidal] [F.IsEquivalence] (h : IsUnitary F) :
    ∃ (G : D ⥤ C) (_ : G.Monoidal) (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 D),
      IsUnitary G ∧ u.hom.IsMonoidal ∧ v.hom.IsMonoidal ∧
      (∀ X, IsUnitaryIso (u.app X)) ∧ (∀ X, IsUnitaryIso (v.app X)) ∧
      ∀ X, F.map (u.hom.app X) ≫ v.hom.app (F.obj X) = 𝟙 _ := by
  obtain ⟨G,u,v,_,a,b,tri⟩ := CStarCategory.dagger_equivalence F h.map
  let e : C ≌ D := ⟨F,G,u,v,tri⟩
  let : e.functor.Monoidal := inferInstanceAs F.Monoidal
  let : G.Monoidal := e.inverseMonoidal
  have mn (d : C ≌ D) [d.functor.Monoidal] :
      letI := d.inverseMonoidal
      d.unitIso.hom.IsMonoidal ∧ d.counitIso.hom.IsMonoidal := by
    let := d.inverseMonoidal
    exact ⟨inferInstanceAs d.unit.IsMonoidal,inferInstanceAs d.counit.IsMonoidal⟩
  have m : u.hom.IsMonoidal := (mn e).1
  have n : v.hom.IsMonoidal := (mn e).2
  refine ⟨G,_,u,v,?_,m,n,a,b,tri⟩
  have p : IsUnitary (𝟭 D) := ⟨fun _ => rfl,DaggerCategory.dagger_id _,fun _ _ =>
    DaggerCategory.dagger_id _⟩
  have q := p.transport v.symm (fun X => (b X).symm)
  have : v.symm.hom.IsMonoidal := inferInstanceAs v.inv.IsMonoidal
  rw [transport_eq v.symm] at q
  exact h.of_comp q

end Inverse
end CatLib.Unitary
