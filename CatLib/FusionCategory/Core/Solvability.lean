/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:45:19 +08:00
-/
module

public import CatLib.FusionCategory.Core.SolvableTower
public import CatLib.FusionCategory.Core.Recovery
public import CatLib.FusionCategory.Grading.EquivariantExtension
public import CatLib.Models.FiniteGroupRepresentations.Solvable

/-! # Solvability detected by Tannakian subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
open FusionSeries ClosedSimpleClasses
universe u
open RightModules FiniteGroupRepresentations GaloisAlgebra
set_option maxHeartbeats 1200000
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (j : LinearBraidedEmbedding k (FDRep k G) C)

attribute [local instance] ClosedSimpleClasses.fusionCategory
open scoped CatLib.SerreSubcategory

theorem solvable_of_group (max : Maximal Tannakian (image j))
    (weak : IsWeaklyGroupTheoreticalFusion k C) [Group.IsSolvable G] :
    IsSolvableFusion k C := by
  let := j.ff.full
  let := j.ff.faithful
  let et := functionAlgebra_connectedEtale j.F
  let A := algebra j.F
  let ρ := mapAction j.F (functionAlgebra k G) (rightTranslation k G)
  let := et.1.1
  let := fusion k A.X et
  let := SimpleClass.fintype k (Modules j.F)
  let : CentralMonObj A.X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := action j.F
  let : RigidCategory (Modules j.F) := (fusion k A.X et).rigid
  let : TensorGroupAction k G (Modules j.F) := GaloisAlgebra.tensorAction k A ρ
  let : NeZero (Fintype.card G : k) := ⟨card_ne_zero_of_fullyFaithful j.F⟩
  obtain ⟨γ,b,_,⟨e⟩,w,u,_⟩ := core j max weak
  let := b.neutralBraided
  let := b.neutralBraidedFusion
  let := SimpleClass.fintype k (γ.Component 1)
  have nil := (integralClasses k (γ.Component 1)).nilpotent_of_adjoint_le
    (nilpotent_of_pointed (k := k) (w.integral_pointed u)) (u.weaklyIntegral.adjoint_le_integral k)
  have t := ClosedSimpleClasses.cyclic_tower nil (⊤ : ClosedSimpleClasses k (γ.Component 1))
  rw [ClosedSimpleClasses.property_top] at t
  have sol := solvable_of_cyclicallyNilpotent (k := k) (γ.cyclic_tower t)
  let := b.gauging
  let := b.gaugedFusion
  exact (HaveEquivalentCenters.ofTensorEquivalence e.equiv).solvable
    (IsSolvableFusion.equivariantization k G (Modules j.F) sol)

/-- A representation presentation with exactly the prescribed image. -/
theorem present {T : ClosedSimpleClasses k C} (t : T.Tannakian) :
    ∃ (H : Type u) (_ : Group H) (_ : Fintype H) (i : LinearBraidedEmbedding k (FDRep k H) C),
      image i = T := by
  let := T.inheritedSymmetry t.1
  obtain ⟨H,g,f,⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k T.Category).mp
    ((T.tannakian_iff t.1).mp t)
  let := Fintype.ofFinite H
  let i : LinearBraidedEmbedding k (FDRep k H) C :=
    { F := e.symm.equiv.functor ⋙ T.property.ι
      ff := e.symm.equiv.fullyFaithfulFunctor.comp T.property.fullyFaithfulι }
  refine ⟨H,g,inferInstance,i,le_antisymm ?_ ?_⟩ <;> apply (property_le_iff ..).mp <;> intro X hx
  · obtain ⟨V,⟨a⟩⟩ := (FusionImage.property k i.F i.ff _).mp hx
    exact T.property.prop_of_iso a (e.equiv.inverse.obj V).property
  · let Y : T.Category := ⟨X,hx⟩
    exact (FusionImage.property k i.F i.ff _).mpr
      ⟨e.equiv.functor.obj Y,⟨T.property.ι.mapIso (e.equiv.unitIso.symm.app Y)⟩⟩

/-- Natale, Theorem 5.1, implications (ii) to (i) to (iii) to (ii). -/
theorem solvable_iff_maximal (weak : IsWeaklyGroupTheoreticalFusion k C) :
    IsSolvableFusion k C ↔ ∃ T : ClosedSimpleClasses k C,
      Maximal Tannakian T ∧ IsSolvableFusion k T.Category := by
  constructor
  · intro h
    obtain ⟨H,_,_,i,m⟩ := CrossedBraiding.maximal_embedding k C
    exact ⟨_,m,h.subcategory _⟩
  · rintro ⟨T,m,h⟩
    obtain ⟨H,g,f,i,rfl⟩ := present m.1
    let e := presentation i _ rfl
    let := (FiniteGroupRepresentations.solvable_iff k H).mp (h.of_full e.symm.equiv.functor)
    exact solvable_of_group i m weak

theorem solvable_iff_all (weak : IsWeaklyGroupTheoreticalFusion k C) :
    IsSolvableFusion k C ↔ ∀ T : ClosedSimpleClasses k C,
      T.Tannakian → IsSolvableFusion k T.Category := by
  refine ⟨fun h T _ => h.subcategory T,fun h => (solvable_iff_maximal weak).mpr ?_⟩
  obtain ⟨H,_,_,i,m⟩ := CrossedBraiding.maximal_embedding k C
  exact ⟨_,m,h _ m.1⟩

end CatLib.Deequivariantization
