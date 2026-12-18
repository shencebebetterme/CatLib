/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:11:56 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupActions
public import CatLib.GroupTheory.EtaleTransfer

/-! # Projective conjugation transport on subgroup bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
universe u
variable {G k : Type u} [Group G] [Field k] [Finite G] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h} (M : Bimod P.alg Q.alg)

variable {a b c : G}

def leftMap (x : P.H) (p : x.val*a = b) : fiber M a →ₗ[k] fiber M b where
  toFun := left M x p
  map_add' := by intros; unfold left; erw [pureTensor_add_right,map_add]
  map_smul' := left_smul M x p

theorem left_injective (x : P.H) (p : x.val*a = b) :
    Function.Injective (leftMap M x p) :=
  (injective_iff_map_eq_zero _).mpr fun _ e => Classical.byContradiction fun hv => left_ne_zero M x p hv e

def leftEquiv (x : P.H) (p : x.val*a = b) : fiber M a ≃ₗ[k] fiber M b := by
  let (g : G) : Module.Finite k (fiber M g) := M.X.property.2 g
  have u := left_injective M x p
  refine LinearEquiv.ofBijective _ ⟨u, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective u) ?_)).mp u⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (left_injective M x⁻¹ (by subst b; simp))

def rightMap (x : Q.H) (p : a*x.val = b) : fiber M a →ₗ[k] fiber M b where
  toFun := right M x p
  map_add' := by intros; unfold right; erw [pureTensor_add_left,map_add]
  map_smul' := right_smul M x p

theorem right_injective (x : Q.H) (p : a*x.val = b) :
    Function.Injective (rightMap M x p) :=
  (injective_iff_map_eq_zero _).mpr fun _ e => Classical.byContradiction fun hv => right_ne_zero M x p hv e

def rightEquiv (x : Q.H) (p : a*x.val = b) : fiber M a ≃ₗ[k] fiber M b := by
  let (g : G) : Module.Finite k (fiber M g) := M.X.property.2 g
  have u := right_injective M x p
  refine LinearEquiv.ofBijective _ ⟨u, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective u) ?_)).mp u⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (right_injective M x⁻¹ (by subst b; simp))

variable (N : Bimod P.alg P.alg)

/-- Transfer the right translate back along the left translation. -/
def transport (x : P.H) (p : a*x.val = x.val*b) : fiber N a ≃ₗ[k] fiber N b :=
  (rightEquiv N x (rfl : a*x.val = _)).trans (leftEquiv N x p.symm).symm

theorem left_transport (x : P.H) (p : a*x.val = x.val*b) (v : fiber N a) :
    left N x p.symm (transport N x p v) = right N x rfl v :=
  (leftEquiv N x p.symm).apply_symm_apply _

/-- The subgroup cochain cancels, leaving precisely the multiplier of
the half-braiding in the twisted graded category. -/
theorem transport_comp (x y : P.H) (p : a*x.val=x.val*b) (q : b*y.val=y.val*c)
    (v : fiber N a) (t : a*(x*y).val=(x*y).val*c) :
    transport N y q (transport N x p v) =
      ((doubleTheta ω a x y : kˣ) : k) • transport N (x*y) t v := by
  have r : a*x.val*y.val=a*(x*y).val := mul_assoc ..
  have s : x.val*(b*y.val)=a*(x*y).val := by rw [← mul_assoc, ← p, r]
  have z := right_assoc N x y rfl r rfl v
  rw [← left_transport N x p, middle_assoc N x y p.symm r rfl s,
    ← left_transport N y q] at z
  let w := transport N y q (transport N x p v)
  have l := left_assoc N x y q.symm s t.symm w
  apply left_injective N (x*y) t.symm
  change left N (x*y) t.symm w = left N (x*y) t.symm _
  rw [left_smul,left_transport, doubleTheta, rightConjugation_target p,
    rightConjugation_target (show a*(x.val*y.val)=(x.val*y.val)*c from t)]
  apply smul_right_injective _ (Units.ne_zero (P.ψ x y))
  dsimp only
  rw [l]
  apply smul_right_injective _ (Units.ne_zero (ω x b y))
  dsimp only
  rw [smul_comm (ω x b y : k) (ω x y c : k), show
    (ω x b y : k) • left N x s (left N y q.symm w) = _ from z]
  simp only [smul_smul, Units.val_div_eq_div_val, Units.val_mul]
  congr 1
  field_simp

end CatLib.GroupIndicator
