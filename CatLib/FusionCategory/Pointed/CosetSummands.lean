/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:23:01 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BimoduleInvertible
public import CatLib.FusionCategory.Pointed.DoubleCosetGrading
public import CatLib.TensorCategory.Module.AlgebraExtension
public import CatLib.Models.GradedVec.Twist.SubgroupInclusion

import CatLib.FusionCategory.Grading.BimoduleProjector
import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Simple constituents of a graded group algebra over a subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra GradedVec
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
variable {φ : (⊤ : Subgroup G) → (⊤ : Subgroup G) → kˣ}
  {hφ : IsSubgroupAlgebraCochain ω ⊤ φ}
local notation "Big" => algebra (⊤ : Subgroup G) (Set.toFinite _) φ hφ hω
variable (f : algebra H (Set.toFinite _) ψ hψ hω ⟶ algebra ⊤ (Set.toFinite _) φ hφ hω)
local notation "V" => Bimodule.extension f
variable [IsAlgClosed k] [CharZero k] {P Q : GroupTheoreticalCategory hω H ψ hψ}
  {x y : G}

variable [H.Normal]
local notation "π" => QuotientGroup.mk' H

omit [Finite G] in
theorem coset_eq : DoubleCoset.mk H H x = DoubleCoset.mk H H y ↔ π x = π y := by
  constructor
  · intro e
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
    have one {g : G} (hg : g ∈ H) : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [map_mul,map_mul,one hu,one hv,one_mul,mul_one]
  · intro e
    exact DoubleCoset.eq.mpr ⟨1,H.one_mem,x⁻¹*y,QuotientGroup.eq.mp e,by group⟩

omit [H.Normal] [IsAlgClosed k] [CharZero k] in
theorem extension_rank (x : G) : Module.finrank k ((V).X.obj.obj ⟨x⟩) = 1 :=
  (supportedLines_finrank k ((⊤ : Subgroup G) : Set G) (Set.toFinite _) x).trans
    (ite_eq_left (Subgroup.mem_top x))

omit [H.Normal] [IsAlgClosed k] [CharZero k] in
theorem fibre_iso (r : Retract P (V)) (hx : HasDegree P x) :
    Module.finrank k (P.X.obj.obj ⟨x⟩) = 1 ∧ Function.Surjective (r.i.hom.hom.app ⟨x⟩) := by
  let t := (r.map (Bimod.forget (Alg) (B := Alg))).map (GradedVec.eval k x)
  let : Module.Finite k (P.X.obj.obj ⟨x⟩) := P.X.property.2 x
  let : Module.Finite k ((V).X.obj.obj ⟨x⟩) := (V).X.property.2 x
  let : Nontrivial (P.X.obj.obj ⟨x⟩) := hx
  have inj : Function.Injective (r.i.hom.hom.app ⟨x⟩).hom :=
    (ModuleCat.mono_iff_injective t.i).mp inferInstance
  have d : Module.finrank k (P.X.obj.obj ⟨x⟩) = Module.finrank k ((V).X.obj.obj ⟨x⟩) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
      (by rw [extension_rank]; exact Module.finrank_pos)
  exact ⟨d.trans (extension_rank f x),
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp inj⟩

theorem coset_invertible [Simple P] (r : Retract P (V)) (hx : HasDegree P x) :
    IsTensorInvertible P := by
  apply invertible_of_finrank P x
  intro y
  split
  · next h => exact (fibre_iso f r (hx.transport (coset_eq.mpr (QuotientGroup.eq.mpr h)))).1
  · next h =>
      by_contra nz
      have a : HasDegree P y := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero nz)
      exact h (QuotientGroup.eq.mp (coset_eq.mp (hx.unique a)))

omit [H.Normal] in
theorem coset_unique [Simple P] [Simple Q] (r : Retract P (V)) (s : Retract Q (V))
    (hx : HasDegree P x) (hy : HasDegree Q x) : Nonempty (P ≅ Q) := by
  suffices r.i ≫ s.r ≠ 0 by
    let := isIso_of_hom_simple this
    exact ⟨asIso (r.i ≫ s.r)⟩
  intro z
  have t := congrArg Bimod.Hom.hom z
  rw [FusionGrading.bimod_zero_hom (k := k)] at t
  have eq : r.i.hom.hom.app ⟨x⟩ ≫ s.r.hom.hom.app ⟨x⟩ = 0 :=
    congrArg (fun m => m.hom.app ⟨x⟩) t
  let : Epi (r.i.hom.hom.app ⟨x⟩) := (ModuleCat.epi_iff_surjective _).mpr (fibre_iso f r hx).2
  have zero := (cancel_epi (r.i.hom.hom.app ⟨x⟩)).mp (eq.trans comp_zero.symm)
  let a := (s.map (Bimod.forget (Alg) (B := Alg))).map (GradedVec.eval k x)
  exact not_nontrivial_iff_subsingleton.mpr
    (ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_epi_eq_zero a.r zero)) hy


omit [H.Normal] in
/-- Multiplication remains nonzero on any two nonzero summands. -/
theorem summand_product_ne_zero (r : Retract P (V)) (s : Retract Q (V))
    (hx : HasDegree P x) (hy : HasDegree Q y) :
    (r.i ⊗ₘ s.i) ≫ Bimodule.multiply f ≠ 0 := by
  let a : ((V).X.obj.obj ⟨x⟩) := fun _ => 1
  let b : ((V).X.obj.obj ⟨y⟩) := fun _ => 1
  obtain ⟨u,hu⟩ := (fibre_iso f r hx).2 a
  obtain ⟨v,hv⟩ := (fibre_iso f s hy).2 b
  intro z
  have e := (Bimodule.multiply_apply f r.i s.i).symm
  rw [z,FusionGrading.bimod_zero_hom (k := k),comp_zero] at e
  have t : (r.i.hom.hom ⊗ₘ s.i.hom.hom) ≫ multiplication ⊤ (Set.toFinite _) φ = 0 :=
    congrArg (fun m => m.hom) e
  have d := congrArg (fun m => m.app ⟨x*y⟩ (pureTensor P.X.obj Q.X.obj rfl u v)
    ⟨Subgroup.mem_top _⟩) t
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,tensorHom_pureTensor,hu,hv] at d
  erw [multiplication_apply ⊤ _ φ (Subgroup.mem_top x) (Subgroup.mem_top y)] at d
  change (φ ⟨x,_⟩ ⟨y,_⟩ : k) * 1 * 1 = 0 at d
  simp at d

include f in
/-- The graded group algebra supplies multiplicative invertible representatives
of every quotient degree. The choice of the coset representatives is immaterial. -/
theorem coset_summands :
    ∃ i : G ⧸ H → SimpleClass D,
      (∀ x : G, HasDegree (i (π x)).rep x) ∧
      (∀ g, IsTensorInvertible (i g).rep) ∧
      ∀ g h, Nonempty ((i g).rep ⊗ (i h).rep ≅ (i (g*h)).rep) := by
  have hit (g : G ⧸ H) : ∃ j : SimpleClass D, HasDegree j.rep g.out ∧
      Nonempty (Retract j.rep (V)) := by
    have a : HasDegree (V) g.out := Module.nontrivial_of_finrank_pos
      (show 0 < Module.finrank k ((V).X.obj.obj ⟨g.out⟩) by rw [extension_rank]; decide)
    obtain ⟨j,d,p,hp⟩ := a.constituent
    obtain ⟨u,h⟩ := (IsMultifusionCategory.semisimple (k := k) (V)).simple_map_retract hp
    exact ⟨j,d,⟨⟨p,u,h⟩⟩⟩
  choose i d hr using hit
  let r (g : G ⧸ H) := (hr g).some
  have inv (g) := coset_invertible f (r g) (d g)
  have out (g : G ⧸ H) : π g.out = g := Quotient.out_eq g
  refine ⟨i,fun x => (d _).transport (coset_eq.mpr (out _)),inv,fun g h => ?_⟩
  let := (inv h).isEquivalence_tensorRight
  let : Simple ((i g).rep ⊗ (i h).rep) := simple_obj (tensorRight (i h).rep) (i g).rep
  have nz := summand_product_ne_zero f (r g) (r h) (d g) (d h)
  obtain ⟨u,hu⟩ := (IsMultifusionCategory.semisimple (k := k) (V)).simple_map_retract nz
  exact coset_unique f ⟨_,u,hu⟩ (r _) ((d g).mul (d h))
    ((d _).transport (coset_eq.mpr (by rw [map_mul,out,out,out])))

end CatLib.GroupTheoreticalCategory
