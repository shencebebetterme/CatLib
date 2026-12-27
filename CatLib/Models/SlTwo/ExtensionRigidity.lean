/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:08:36 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionGraphs
public import CatLib.Models.SlTwo.RibbonWeights
public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.FusionCategory.EtaleTrace
public import CatLib.CategoryTheory.Semisimple.HomMultiplicity

/-! # Perfect pairings and SU(2) extensions

For a commutative, connected algebra of trivial twist in a positive
ribbon fusion category, a perfect multiplication pairing is equivalent
to separability. The form can then be chosen to take the value one at
the unit. In SU(2) the rank further determines the underlying object.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace FusionCenter.PositiveRibbon
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (pos : PositiveRibbon r) (A : C) [MonObj A]
include pos

theorem connectedEtale_iff_exactPairing (ht : r.θ.hom.app A = 𝟙 A) :
    IsConnectedEtaleAlgebraObject ℂ A ↔
      IsCommMonObj A ∧ Module.finrank ℂ (𝟙_ C ⟶ A) = 1 ∧
      ∃ (t : A ⟶ 𝟙_ C) (p : ExactPairing A A), t ≠ 0 ∧ p.evaluation' = μ[A] ≫ t := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := Frobenius.FiberPairing.exists_retraction ℂ h
    let := Frobenius.FiberPairing.perfect ℂ h t e
    let := FusionCategory.simpleUnit (C:=C) ℂ
    refine ⟨h.1.1,h.2,t,FrobeniusPairing.exactPairing t,?_,FrobeniusPairing.toDual_evaluation t⟩
    intro z
    exact id_nonzero _ (e.symm.trans (by rw [z,Limits.comp_zero]))
  · rintro ⟨comm,dim,t,p,_,cap⟩
    apply connectedEtale_of_perfect_pairing ℂ r A dim t p cap ht
    have nz : ¬ Limits.IsZero A := by
      intro z
      let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
      exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R:=ℂ)).symm.trans dim)
    have ne : ribbonTrace ℂ r A (𝟙 A) ≠ 0 := by
      rw [pos.dimension_eq_fpDim,Complex.ofReal_ne_zero]
      exact (fusionFPDim_pos_of_nonzero ℂ A nz).ne'
    rw [ribbonTrace_id_eq_pivotalDimension] at ne
    exact fun z => ne (by unfold pivotalDimension; rw [show r.toPivotal.dim A = 0 from End.ext z,map_zero])

/-- The normalized formulation includes the dimension and normalization
conditions of the rigid algebra definition of Kirillov and Ostrik. -/
theorem connectedEtale_iff_normalized (ht : r.θ.hom.app A = 𝟙 A) :
    IsConnectedEtaleAlgebraObject ℂ A ↔
      IsCommMonObj A ∧ Module.finrank ℂ (𝟙_ C ⟶ A) = 1 ∧
      (∃ (t : A ⟶ 𝟙_ C) (p : ExactPairing A A), η[A] ≫ t = 𝟙 _ ∧ p.evaluation' = μ[A] ≫ t) ∧
      pivotalDimension ℂ r.toPivotal A ≠ 0 := by
  constructor
  · intro h
    obtain ⟨t,e⟩ := Frobenius.FiberPairing.exists_retraction ℂ h
    let := Frobenius.FiberPairing.perfect ℂ h t e
    exact ⟨h.1.1,h.2,⟨t,FrobeniusPairing.exactPairing t,e,FrobeniusPairing.toDual_evaluation t⟩,
      h.pivotalDimension_ne_zero r ht⟩
  · rintro ⟨comm,dim,⟨t,p,e,cap⟩,_⟩
    let := FusionCategory.simpleUnit (C:=C) ℂ
    refine (pos.connectedEtale_iff_exactPairing A ht).mpr ⟨comm,dim,t,p,?_,cap⟩
    intro z
    exact id_nonzero _ (e.symm.trans (by rw [z,Limits.comp_zero]))

end FusionCenter.PositiveRibbon

namespace SlTwo.SU2
variable {k : ℕ} {A B : SU2 k} [MonObj A] [MonObj B]

theorem extension_graph_of_perfect_pairing (hk : 1 ≤ k) (A : SU2 k) [MonObj A] [IsCommMonObj A]
    (ht : (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A = 𝟙 A)
    (connected : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A) = 1) (t : A ⟶ 𝟙_ (SU2 k))
    (p : ExactPairing A A) (ne : t ≠ 0) (cap : p.evaluation' = μ[A] ≫ t) :
    HasExtensionGraph hk A :=
  extension_graph hk A ht (((standard_positive k).connectedEtale_iff_exactPairing A ht).mpr
    ⟨inferInstance,connected,t,p,ne,cap⟩)

theorem iso_of_line_multiplicities {X Y : SU2 k}
    (m : ∀ a, Module.finrank ℂ (line k a ⟶ X) = Module.finrank ℂ (line k a ⟶ Y)) :
    Nonempty (X ≅ Y) := by
  let := AdmitsLocallyFinite.ofExisting ℂ (C:=SU2 k)
  let : HasSimpleBiproducts (SU2 k) :=
    ⟨fun X => (hasSimpleBiproduct_iff X).mpr (IsMultifusionCategory.semisimple ℂ X)⟩
  apply TensorCategory.nonempty_iso_of_finrank_hom_eq ℂ
  intro i
  obtain ⟨a,rfl⟩ := (labels k).surjective i
  let e : (labels k a).rep ≅ line k a := SimpleClass.repOfIso (line k a)
  rw [(Linear.homCongr ℂ e (Iso.refl X)).finrank_eq,
    (Linear.homCongr ℂ e (Iso.refl Y)).finrank_eq,m]

theorem iso_of_module_rank (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (eq : Nat.card (SimpleClass (RightModules A)) = Nat.card (SimpleClass (RightModules B))) :
    Nonempty (A ≅ B) := by
  obtain ⟨s,sa,ma⟩ := extension_support_rank A ha ((standard_positive k).twist_eq_id ha)
  obtain ⟨t,sb,mb⟩ := extension_support_rank B hb ((standard_positive k).twist_eq_id hb)
  have same : s = t := by
    rcases sa with u|u|u|u <;> rcases sb with v|v|v|v <;> first | omega | grind
  exact iso_of_line_multiplicities (fun a => by rw [ma,mb,same])

end SlTwo.SU2
end CatLib
