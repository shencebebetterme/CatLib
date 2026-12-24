/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:04:14 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.BraidedHopfAlgebra
public import CatLib.HopfAlgebra.QuantumDouble.Presentation

/-! # The smash product algebra of a braided Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)


def relation (h : H) (x : V) : V ⊗[k] H :=
  TensorProduct.map (b.action.toLinearMap.flip x) LinearMap.id (comul h)

abbrev Smash := OrderedPresentation.Quotient (relation b)

-- Short instance paths also keep iterated tensor products manageable.
instance ringSmash : Ring (Smash b) := inferInstance
instance algebraSmash : Algebra k (Smash b) := inferInstance

def j : V →ₐ[k] Smash b := left (relation b)
def i : H →ₐ[k] Smash b := right (relation b)

theorem relation_apply (h : H) (x : V) {ι : Type u} (r : Coalgebra.Repr k h ι) :
    relation b h x = ∑ n ∈ r.index, b.action (r.left n) x ⊗ₜ[k] r.right n := by
  rw [relation,← r.eq,map_sum]
  rfl

theorem cross_mul (h : H) (x : V) {ι : Type u} (r : Coalgebra.Repr k h ι) :
    i b h * j b x = ∑ n ∈ r.index, j b (b.action (r.left n) x) * i b (r.right n) := by
  rw [i,j,cross,relation_apply b h x r,map_sum]
  rfl

instance [FiniteDimensional k V] [FiniteDimensional k H] : FiniteDimensional k (Smash b) :=
  Module.Finite.of_surjective _ (ordered_surjective (relation b))

def act : Smash b →ₐ[k] Module.End k V :=
  OrderedPresentation.lift (relation b) (Algebra.lmul k V) b.action fun h x => by
    let r := ℛ k h
    rw [relation_apply b h x r,map_sum]
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact b.action_mul h r x y

def p : Smash b →ₗ[k] V := act b |>.toLinearMap.flip 1

theorem p_j (x : V) : p b (j b x) = x := by
  change act b (j b x) 1 = x
  rw [act,j,lift_left]
  exact mul_one x

theorem p_left (h : H) (a : Smash b) : p b (i b h * a) = b.action h (p b a) := by
  change act b (i b h * a) 1 = _
  rw [map_mul,act,i,lift_right]
  rfl

theorem p_right (a : Smash b) (h : H) : p b (a * i b h) = counit (R := k) h • p b a := by
  change act b (a * i b h) 1 = _
  rw [map_mul,act,i,lift_right,Module.End.mul_apply,b.action_one,map_smul]
  rfl

def augmentation : V →ₐ[k] k :=
  AlgHom.ofLinearMap (counit (R := k)) b.counit_one b.counit_mul

def π : Smash b →ₐ[k] H :=
  OrderedPresentation.lift (relation b) ((Algebra.ofId k H).comp (augmentation b))
    (AlgHom.id k H) fun h x => by
      let r := ℛ k h
      rw [relation_apply b h x r,map_sum]
      change h * algebraMap k H (counit (R := k) x) =
        ∑ n ∈ r.index, algebraMap k H (counit (R := k) (b.action (r.left n) x)) * r.right n
      simp only [b.counit_action,← Algebra.smul_def,← Algebra.commutes,
        mul_comm (counit (R := k) _ : k) (counit (R := k) x),mul_smul]
      rw [← Finset.smul_sum,sum_counit_smul]

theorem π_i (h : H) : π b (i b h) = h := by rw [π,i,lift_right]; rfl

theorem π_j (x : V) : π b (j b x) = algebraMap k H (counit (R := k) x) := by
  rw [π,j,lift_left]
  rfl

end CatLib.YetterDrinfeld.Bosonization
