/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:44:58 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.GaugeTransport
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Linear.SchurIso

/-! # A trivial tensor functor acts by scalars on each vertex

The marking of each simple line may be independent of the chosen
monoidal natural isomorphism with the identity. Their ratio is a
nonzero scalar, so only a scalar matrix can occur on a fully active
multiplicity space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem Recoupling.mapVertex_iso_id {C : Type*} [Category* C] [MonoidalCategory C]
    {F : C ⥤ C} [F.Monoidal] (e : F ≅ 𝟭 C) [e.hom.IsMonoidal]
    {X Y Z : C} (v : Z ⟶ X ⊗ Y) :
    Recoupling.mapVertex F (e.app X) (e.app Y) (e.app Z) v = v := by
  have t := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  rw [id_μ,Category.comp_id] at t
  simp only [Recoupling.mapVertex,Iso.app_hom,Iso.app_inv,← t,δ_μ_assoc,e.hom.naturality,
    Iso.inv_hom_id_app_assoc,Functor.id_map]

namespace FusionMultiplicity.Rules.Recoupling
open CatLib.Recoupling

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M} {P : N.Recoupling k}
    {F : P.Space ⥤ P.Space} [F.Monoidal] {T : I → I → I → Matrix M M k}

theorem Carries.scalar_of_iso (f : P.Carries F id T) (h : MonoidallyIsomorphic F (𝟭 P.Space))
    (a b c : I) (all : ∀ i, N.allows a b c i) :
    ∃ d : k, T a b c = d • 1 := by
  obtain ⟨j,hj⟩ := f
  obtain ⟨e,m⟩ := h
  have line (x : I) : ∃ s : kˣ, j x = scaleIsoByUnit s (e.app (P.simpleLine x)) := by
    have p := bijective_algebraMap_end_of_iso (j x).symm (GradedVec.line_scalars k x)
    obtain ⟨s,hs⟩ := exists_unit_smul_iso p (j x) (e.app (P.simpleLine x))
    exact ⟨s,Iso.ext hs⟩
  choose s hs using line
  have li : LinearIndependent k (P.slotVertex a b c) :=
    (N.slot_independent k a b c).comp (fun i => ⟨i,all i⟩)
      (fun _ _ h => congrArg Subtype.val h)
  refine ⟨↑(s a * s b / s c),?_⟩
  ext i l
  apply Fintype.linearIndependent_iffₛ.mp li (T a b c i) (((↑(s a * s b / s c) : k) • 1 : Matrix M M k) i) ?_ l
  have t := hj a b c i
  rw [hs,hs,hs,mapVertex_scale,mapVertex_iso_id] at t
  simpa [Matrix.one_apply] using t.symm

end FusionMultiplicity.Rules.Recoupling
end CatLib
