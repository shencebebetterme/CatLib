/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:44:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.SimpleTensor
public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.FiniteSubcategory

/-! # Ordinary finite-dimensional type-one representations

The ordinary Drinfeld–Jimbo algebra acts on the underlying finite representation.
At a parameter of infinite order the type-one objects are closed under subquotients,
and their inclusion into finite representations is exact.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ModuleRep HopfAlgebra
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k] (D : Datum k I)

/-- The type-one condition as a property of ordinary representations. -/
def ordinaryTypeOne : ObjectProperty (FiniteModuleRep k (U D)) :=
  fun X => D.IsTypeOneModule (Action X.ρ)

/-- The full subcategory of finite-dimensional ordinary type-one representations. -/
abbrev FiniteTypeOne := (ordinaryTypeOne D).FullSubcategory

namespace FiniteTypeOne

variable {D} {X Y : FiniteModuleRep k (U D)}

/-- An intertwiner is linear over the root-lattice presentation. -/
def rootMap (f : X ⟶ Y) :
    Action (rootAction D X.ρ) →ₗ[D.rootLattice.AlgebraOf] Action (rootAction D Y.ρ) where
  toFun x := Action.of _ (f.hom.hom ((Action.of _).symm x))
  map_add' _ _ := by simp
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := (Action.of _).surjective x
    simp only [RingHom.id_apply, Action.smul_of, LinearEquiv.symm_apply_apply,
      rootAction, AlgHom.comp_apply, f.comm]

@[simp] theorem rootMap_of (f : X ⟶ Y) (x : X.V) :
    rootMap f (Action.of _ x) = Action.of _ (f.hom.hom x) := rfl

theorem of_mono (hq : ¬ IsOfFinOrder D.q) (f : X ⟶ Y) [Mono f]
    (hY : ordinaryTypeOne D Y) : ordinaryTypeOne D X := by
  have hf : Function.Injective f.hom.hom := (ModuleCat.mono_iff_injective
    ((FiniteModuleRep.forget k _).map f)).mp inferInstance
  have hi : Function.Injective (rootMap f) := by
    intro x y h
    obtain ⟨x, rfl⟩ := (Action.of _).surjective x
    obtain ⟨y, rfl⟩ := (Action.of _).surjective y
    rw [rootMap_of, rootMap_of] at h
    exact congrArg _ (hf ((Action.of _).injective h))
  let e := LinearEquiv.ofInjective (rootMap f) hi
  exact typeOne_action_iff.mpr
    (((typeOne_action_iff.mp hY).submodule (D.generic_powers hq) (rootMap f).range).of_surjective
      e.symm.toLinearMap e.symm.surjective)

theorem of_epi (f : X ⟶ Y) [Epi f] (hX : ordinaryTypeOne D X) : ordinaryTypeOne D Y := by
  have hf : Function.Surjective f.hom.hom := (ModuleCat.epi_iff_surjective
    ((FiniteModuleRep.forget k _).map f)).mp inferInstance
  refine typeOne_action_iff.mpr ((typeOne_action_iff.mp hX).of_surjective (rootMap f) ?_)
  intro y
  obtain ⟨y, rfl⟩ := (Action.of _).surjective y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Action.of _ x, rfl⟩

theorem unit_weight (D : Datum k I) (v : k) (i : I) :
    (FiniteModuleRep.unit k (U D)).ρ (K D i) v = weight (D.param i) 0 • v := by
  rw [FiniteModuleRep.unit_ρ_apply, (isGroupLike_K D i).counit_eq_one]
  simp [weight]

theorem unit (D : Datum k I) : ordinaryTypeOne D (𝟙_ (FiniteModuleRep k (U D))) :=
  (typeOne_iff_basis D (FiniteModuleRep.unit k (U D)).ρ).mpr
    ⟨1, Module.Basis.singleton (Fin 1) k, fun _ _ => 0, fun _ => unit_weight D _⟩

theorem tensor (hX : ordinaryTypeOne D X) (hY : ordinaryTypeOne D Y) :
    ordinaryTypeOne D (X ⊗ Y) :=
  isTypeOne_tensorRep (ρ := X.ρ) (σ := Y.ρ) hX hY

instance (D : Datum k I) : (ordinaryTypeOne D).IsMonoidal where
  prop_unit := unit D
  prop_tensor _ _ := tensor

theorem sum {n : ℕ} (M : Fin n → FiniteModuleRep k (U D)) (h : ∀ j, ordinaryTypeOne D (M j)) :
    ordinaryTypeOne D (⨁ M) := by
  let Z := ⨁ M
  let S := {v : Z.V | ∃ x : I → ℤ, ∀ i, Z.ρ (K D i) v = weight (D.param i) (x i) • v}
  change Submodule.span k S = ⊤
  have hι (j : Fin n) (v : (M j).V) : (biproduct.ι M j).hom.hom v ∈ Submodule.span k S := by
    obtain ⟨m,b,x,hb⟩ := (typeOne_iff_basis D (M j).ρ).mp (h j)
    rw [← b.sum_repr v, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨x a, fun i => ?_⟩
    rw [← (biproduct.ι M j).comm, hb, map_smul]
  let F := FiniteModuleRep.forget k (U D)
  have e := congrArg F.map (biproduct.total (f := M))
  rw [F.map_sum, F.map_id] at e
  apply top_unique
  intro v _
  have ev := congrArg (fun f => (ModuleCat.Hom.hom f) v) e
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at ev
  change _ = v at ev
  rw [← ev]
  exact Submodule.sum_mem _ fun j _ => hι j ((biproduct.π M j).hom.hom v)

/-- Both dual actions send an integral weight basis to the dual basis with
opposite weights, since both antipodes invert the torus. -/
theorem dualOf (s : U D →ₗ[k] U D) (s₁ : s 1 = 1)
    (sm : ∀ a b, s (a * b) = s b * s a) (hs : ∀ i, s (K D i) = Kinv D i)
    (hX : ordinaryTypeOne D X) : ordinaryTypeOne D (FiniteModuleRep.dualOf X s s₁ sm) := by
  obtain ⟨n, b, x, hb⟩ := (typeOne_iff_basis D X.ρ).mp hX
  refine (typeOne_iff_basis D _).mpr ⟨n, b.dualBasis, fun j i => -x j i, fun j i => ?_⟩
  change (X.ρ (s (K D i))).dualMap (b.dualBasis j) = weight (D.param i) (-x j i) • b.dualBasis j
  rw [hs]
  apply b.ext
  intro a
  have e : X.ρ (Kinv D i) (b a) = weight (D.param i) (-x a i) • b a := by
    have h := LinearMap.congr_fun (congrArg X.ρ (Kinv_mul_K D i)) (b a)
    rw [map_mul, map_one, Module.End.mul_apply, hb a i, map_smul, Module.End.one_apply] at h
    calc
      _ = weight (D.param i) (-x a i) • (weight (D.param i) (x a i) • X.ρ (Kinv D i) (b a)) := by
        rw [smul_smul, weight, weight, ← Units.val_mul, ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul]
      _ = _ := by rw [h]
  rw [LinearMap.dualMap_apply, e, map_smul, LinearMap.smul_apply]
  simp only [Module.Basis.dualBasis_apply_self]
  split_ifs with ha
  · rw [ha]
  · rw [smul_zero, smul_zero]

variable (D)
local instance rigid : RigidCategory (FiniteModuleRep k (U D)) :=
  FiniteModuleRep.rigidCategory (hasBijectiveAntipode D)

theorem closed (hq : ¬ IsOfFinOrder D.q) :
    IsTensorSubcategory (ordinaryTypeOne D) where
  unit := unit D
  tensor := tensor
  sum := sum
  subquotient := by
    rintro X Y ⟨S, i, p, hi, hp⟩ hY
    exact of_epi p (of_mono hq i hY)
  dual h := by
    refine ⟨dualOf _ (hasBijectiveAntipode D).inverse_one (hasBijectiveAntipode D).inverse_mul (fun i => ?_) h,
      dualOf _ antipode_one antipode_mul_antidistrib (fun i => ?_) h⟩
    · apply (hasBijectiveAntipode D).1
      exact ((hasBijectiveAntipode D).antipode_inverse _).trans (antipode_gen D (.Kinv i)).symm
    · exact antipode_gen D (.K i)

@[instance_reducible] def abelian (hq : ¬ IsOfFinOrder D.q) : Abelian (FiniteTypeOne D) :=
  (closed D hq).abelian

theorem preservesFiniteLimits (hq : ¬ IsOfFinOrder D.q) :
    PreservesFiniteLimits (ordinaryTypeOne D).ι :=
  (closed D hq).preservesFiniteLimits_ι

theorem preservesFiniteColimits (hq : ¬ IsOfFinOrder D.q) :
    PreservesFiniteColimits (ordinaryTypeOne D).ι :=
  (closed D hq).preservesFiniteColimits_ι

end FiniteTypeOne
end CatLib.QuantumGroup
