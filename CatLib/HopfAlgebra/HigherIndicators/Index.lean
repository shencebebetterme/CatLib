/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:25:07 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Phase
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.TensorCategory.Tannaka.FiberDimension
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The scalar subgroup has order equal to the spectral index -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]

variable (X : FiniteModuleRep k H)
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "b" => fusionClassBasis («C» := FiniteModuleRep k H) k
local notation "x₀" => fusionObjectClass k X
local notation "P" => tensorPowerObject X
local notation "G" => FiniteModuleRep.forget k H
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "F" => fiber k (S)
local notation "p" => BasedRingData.returnPeriod (B) (x₀)

local notation "α₀" => action k X

def scalars : Subgroup (GroupLike k (E)) where
  carrier := {g | ∃ z : kˣ, (α₀) g.val = (z : k) • 1}
  one_mem' := ⟨1,by change (α₀) 1 = (1 : k) • 1; rw [one_smul,map_one]⟩
  mul_mem' := by
    rintro a c ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z*w,by rw [GroupLike.val_mul,map_mul,hz,hw,smul_mul_assoc,one_mul,
      smul_smul,Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨z,hz⟩
    refine ⟨z⁻¹,?_⟩
    have u : (α₀) a.val * (α₀) (a⁻¹).val = 1 := by
      rw [← map_mul,← GroupLike.val_mul,mul_inv_cancel,GroupLike.val_one,map_one]
    rw [hz,smul_mul_assoc,one_mul] at u
    rw [← u,smul_smul,Units.inv_mul,one_smul]

local notation "Γ" => scalars k X

theorem scalar_central (g : Γ) (a : E) : Commute g.val.val a := by
  obtain ⟨z,hz⟩ := g.property
  exact central k X g.val.isGroupLikeElem_val hz a

theorem unique_scalar {a c : Γ} {z : k}
    (ea : (α₀) a.val.val = z • 1) (ec : (α₀) c.val.val = z • 1) : a = c :=
  Subtype.ext (GroupLike.val_injective (quotient_unique k X a.val.isGroupLikeElem_val c.val.isGroupLikeElem_val ea ec))

theorem realize_root (z : rootsOfUnity (p) k) :
    ∃ a : Γ, (α₀) a.val.val = (z.val : k) • 1 := by
  obtain ⟨a,ha,ea⟩ := phase_exists k X (z := (z.val : k))
    (congrArg Units.val ((mem_rootsOfUnity _ _).mp z.property))
  exact ⟨⟨⟨a,ha⟩,z.val,ea⟩,ea⟩

def rootMap : rootsOfUnity (p) k →* (Γ) where
  toFun z := (realize_root k X z).choose
  map_one' := unique_scalar k X (realize_root k X 1).choose_spec (by
    change (α₀) 1 = (1 : k) • 1
    rw [map_one,one_smul])
  map_mul' z w := unique_scalar k X (realize_root k X (z*w)).choose_spec (by
    change (α₀) ((realize_root k X z).choose.val.val * (realize_root k X w).choose.val.val) =
      ((z.val : k) * (w.val : k)) • 1
    rw [map_mul,(realize_root k X z).choose_spec,(realize_root k X w).choose_spec,
      smul_mul_assoc,one_mul,smul_smul])

theorem rootMap_apply (z : rootsOfUnity (p) k) :
    (α₀) (rootMap k X z).val.val = (z.val : k) • 1 := (realize_root k X z).choose_spec

variable [Nontrivial X.V]

/-- Every phase occurs once, also for reducible modules. -/
def scalarEquiv : rootsOfUnity (p) k ≃* (Γ) := by
  apply MulEquiv.ofBijective (rootMap k X)
  constructor
  · intro z w h
    apply Subtype.ext
    apply Units.ext
    apply smul_left_injective k (one_ne_zero (α := Module.End k X.V))
    dsimp only
    rw [← rootMap_apply,← rootMap_apply,h]
  · intro a
    obtain ⟨z,hz⟩ := a.property
    have e : z ^ (p) = 1 := Units.ext (scalar_root k X a.val.isGroupLikeElem_val hz)
    exact ⟨⟨z,(mem_rootsOfUnity _ _).mpr e⟩,unique_scalar k X (rootMap_apply k X _) hz⟩

theorem fp_pos : 0 < (B).fpDim (x₀) := by
  rw [← fusionFPDim_eq_basedRing,fusionFPDim_eq_finrank_of_tensorFunctor (G) (fun Y => Y.finite)]
  exact Nat.cast_pos.mpr (show 0 < Module.finrank k X.V from Module.finrank_pos)

theorem period_positive : (p) ≠ 0 :=
  (B).returnPeriod_ne_zero (fusionBasedRingData_isFusion k).2 (fusionObjectClass_nonneg k X)
    (by have h := fp_pos k X; intro e; rw [e,map_zero] at h; exact lt_irrefl _ h)

theorem index_eq : tensorIndex k X = (p) :=
  (B).index_eq_returnPeriod (fusionBasedRingData_isFusion k).2 (fusionObjectClass_nonneg k X)
    (fp_pos k X)

/-- KSZ §5.4. The grouplikes in the Hopf image acting by scalars form a
central cyclic subgroup of order equal to the index of imprimitivity. -/
theorem index [CharZero k] :
    IsCyclic (Γ) ∧ Nat.card (Γ) = tensorIndex k X ∧ ∀ (g : Γ) (a : E), Commute g.val.val a := by
  have : NeZero (p) := ⟨period_positive k X⟩
  refine ⟨isCyclic_of_surjective (scalarEquiv k X) (scalarEquiv k X).surjective,?_,scalar_central k X⟩
  rw [index_eq,← Nat.card_congr (scalarEquiv k X).toEquiv]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity k _

/-- For a simple module the scalar subgroup consists of all grouplikes
central in the Hopf image. -/
theorem scalar_iff_central [Simple X] (g : GroupLike k (E)) :
    g ∈ scalars k X ↔ ∀ a : E, Commute g.val a := by
  refine ⟨fun h => scalar_central k X ⟨g,h⟩, fun h => ?_⟩
  let f : X ⟶ X := ⟨ModuleCat.ofHom ((α₀) g.val), fun a x => by
    have e := congrArg (α₀) (h ((Q) a)).eq
    rw [map_mul,map_mul,action_quotient] at e
    exact DFunLike.congr_fun e x⟩
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k f
  have e : (α₀) g.val = z • 1 := congrArg (fun u : X ⟶ X => u.hom.hom) hz.symm
  have hn : z ≠ 0 := by
    intro h0
    have h1 := scalar_root k X g.isGroupLikeElem_val e
    rw [h0,zero_pow (period_positive k X)] at h1
    exact zero_ne_one h1
  exact ⟨Units.mk0 z hn,e⟩

end CatLib.HopfImage
