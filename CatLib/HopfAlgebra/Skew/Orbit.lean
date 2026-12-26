/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:36:21 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Skew.Functions
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Generation

/-! # Tensor generation for an orbit representation of a smash product -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf.Functions
open SkewMonoidAlgebra Coalgebra HopfAlgebra FiniteDual
open scoped TensorProduct Classical FiniteFunctions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
open CategoryTheory FiniteModuleRep
variable (k : Type u) [Field k] {F G : Type u} [Group F] [Group G] [MulDistribMulAction F G]
variable [Finite F] [Finite G] (p : G)
local notation "H" => SkewMonoidAlgebra (G → k) F

omit [Finite F] [Finite G] in
def operator (f : F) : (G → k) →ₗ[k] Module.End k (F → k) where
  toFun a := {
    toFun v t := a (t • p) * v (f⁻¹ * t)
    map_add' _ _ := funext fun _ => mul_add _ _ _
    map_smul' _ _ := funext fun _ => mul_left_comm _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _

def representation : (H) →ₐ[k] Module.End k (F → k) where
  toFun := extend k (operator k p)
  map_add' := map_add (extend k (operator k p))
  map_zero' := map_zero (extend k (operator k p))
  map_one' := by
    change extend k (operator k p) (single (1 : F) 1) = 1
    rw [extend_single]
    apply LinearMap.ext
    intro v
    funext t
    change 1 * v (1⁻¹ * t) = v t
    rw [inv_one,one_mul,one_mul]
  map_mul' := by
    intro a b
    change extend k (operator k p) (a*b) =
      extend k (operator k p) a * extend k (operator k p) b
    induction a with
    | add x y hx hy => rw [add_mul,map_add,map_add,hx,hy,add_mul]
    | single f x =>
      induction b with
      | add y z hy hz => rw [mul_add,map_add,map_add,hy,hz,mul_add]
      | single g y =>
        rw [single_mul_single,extend_single,extend_single,extend_single]
        apply LinearMap.ext
        intro v
        funext t
        change x (t • p) * y (f⁻¹ • t • p) * v ((f*g)⁻¹ * t) =
          x (t • p) * (y ((f⁻¹*t) • p) * v (g⁻¹ * (f⁻¹ * t)))
        rw [mul_smul,mul_inv_rev,mul_assoc,mul_assoc]
  commutes' := by
    intro r
    change extend k (operator k p) (single (1 : F) (algebraMap k (G → k) r)) = _
    rw [extend_single,Algebra.algebraMap_eq_smul_one (A := Module.End k (F → k))]
    apply LinearMap.ext
    intro v
    funext t
    change r * v (1⁻¹ * t) = r * v t
    rw [inv_one,one_mul]

def orbit : FiniteModuleRep k (H) where
  V := ModuleCat.of k (F → k)
  finite := inferInstanceAs (FiniteDimensional k (F → k))
  ρ := representation k p

local notation "X" => orbit k (F := F) p

omit [Finite G] in
theorem orbit_single (f : F) (a : G → k) (v : F → k) (t : F) :
    ((X).ρ (single f a) v : F → k) t = a (t • p) * v (f⁻¹ * t) := by
  change (extend k (operator k p) (single f a) v) t = _
  rw [extend_single]
  rfl

def coord (g : F) (x : G) : Module.Dual k (H) :=
  FiniteFunctions.ev k x ∘ₗ Finsupp.lapply g ∘ₗ coeffLinearEquiv.toLinearMap

omit [Finite F] [Finite G] [Group F] [Group G] [MulDistribMulAction F G] in
theorem coord_single (g f : F) (x : G) (a : G → k) :
    coord k g x (single f a) = if f = g then a x else 0 := by
  change (Finsupp.single f a : F →₀ (G → k)) g x = _
  by_cases e : f = g <;> simp [e]

theorem tensor_eval (g : F) (x : G) (v : F → k) (t : F) (z : H) :
    pair (coord k g x) (FiniteFunctions.ev k t)
      (TensorProduct.map LinearMap.id ((X).eval v) (comul (R := k) z)) =
      z.coeff g (x * t • p) * v (g⁻¹ * t) := by
  induction z with
  | add a b ha hb => simp only [map_add,ha,hb,coeff_add,Finsupp.add_apply,Pi.add_apply,add_mul]
  | single f a =>
    rw [comul_single]
    have eq (w : (G → k) ⊗[k] (G → k)) :
        pair (coord k g x) (FiniteFunctions.ev k t)
          (TensorProduct.map LinearMap.id ((X).eval v)
            (TensorProduct.map (place k f) (place k f) w)) =
        if f = g then pair (FiniteFunctions.ev k x) (FiniteFunctions.ev k (t • p)) w *
          v (g⁻¹ * t) else 0 := by
      induction w with
      | add a b ha hb =>
        simp only [map_add,ha,hb,add_mul]
        split <;> simp
      | tmul a b =>
        rw [TensorProduct.map_tmul,TensorProduct.map_tmul,pair_tmul,pair_tmul,
          LinearMap.id_apply,place_apply,place_apply,coord_single]
        change _ * (((X).ρ (single f b) v : F → k) t) = _
        rw [orbit_single]
        split
        · subst f; exact (mul_assoc _ _ _).symm
        · exact zero_mul _
    rw [eq,FiniteFunctions.comul_apply]
    change _ = coord k g (x * t • p) (single f a) * _
    rw [coord_single]
    split <;> simp

theorem left_equation {z : H} (h : z ∈ leftKernel (X)) (g : F) (x : G)
    (v : F → k) (t : F) :
    z.coeff g (x * t • p) * v (g⁻¹ * t) = z.coeff g x * v t := by
  rw [← tensor_eval k p,leftKernel.mem_iff.mp h,pair_tmul]
  rfl

/-- A generating orbit is enough for tensor generation. The left kernel
equation kills every nonidentity group coefficient, then forces the identity
coefficient to be constant along the entire subgroup generated by the orbit. -/
theorem trivial_leftKernel (gen : Subgroup.closure (Set.range fun f : F => f • p) = ⊤) :
    leftKernel (X) = ⊥ := by
  apply eq_bot_iff.mpr
  intro z h
  have fixed (x y : G) : z.coeff 1 (x*y) = z.coeff 1 x := by
    have hy : y ∈ Subgroup.closure (Set.range fun f : F => f • p) := by rw [gen]; trivial
    induction hy using Subgroup.closure_induction generalizing x with
    | mem y hmem =>
      obtain ⟨t,rfl⟩ := hmem
      simpa using left_equation k p h 1 x (fun _ => 1) t
    | one => rw [mul_one]
    | mul a b _ _ ha hb => rw [← mul_assoc,hb,ha]
    | inv a _ ha => simpa using (ha (x*a⁻¹)).symm
  refine Algebra.mem_bot.mpr ⟨z.coeff 1 1,?_⟩
  apply SkewMonoidAlgebra.ext
  intro g
  funext x
  change coord k g x (single 1 (algebraMap k (G → k) (z.coeff 1 1))) = z.coeff g x
  rw [coord_single]
  split
  · subst g
    exact (show z.coeff 1 x = z.coeff 1 1 by simpa using fixed 1 x).symm
  next ne =>
    have e := left_equation k p h g x (fun t => if t = 1 then 1 else 0) 1
    simpa [Ne.symm ne] using e

theorem generates [CharZero k] [IsAlgClosed k]
    (gen : Subgroup.closure (Set.range fun f : F => f • p) = ⊤) :
    let := semisimple k (F := F) (G := G)
    let := finiteRigid (k := k) («H» := H)
    IsTensorGenerator (X) := by
  let := semisimple k (F := F) (G := G)
  exact (leftKernel.tensorGenerator_iff _).mpr (trivial_leftKernel k p gen)

end CatLib.SkewHopf.Functions
