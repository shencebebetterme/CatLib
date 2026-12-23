/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:50:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ToralFaithful
public import CatLib.HopfAlgebra.SkewWeights
public import CatLib.HopfAlgebra.CoradicalInjection

/-! # Injectivity on the first layer of a small quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra SkewGeneration
open scoped TensorProduct Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Direction (ι : Type*) := Option (ι × Bool)
variable {ι : Type*} [DecidableEq ι]

def degreeVector : Direction ι → ι → ℤ
  | none => 0
  | some (j,true) => Pi.single j 1
  | some (j,false) => -Pi.single j 1

theorem degreeVector_small (a : Direction ι) (i : ι) : |degreeVector a i| ≤ 1 := by
  rcases a with _ | ⟨j,_|_⟩ <;> simp [degreeVector,Pi.single_apply] <;> split <;> simp

theorem degreeVector_injective : Function.Injective (degreeVector (ι := ι)) := by
  have e (i j : ι) (b c : Bool)
      (h : degreeVector (some (i,b)) = degreeVector (some (j,c))) :
      some (i,b) = some (j,c) := by
    have t := congrFun h i
    by_cases hij : i = j
    · subst j; cases b <;> cases c <;> first | rfl | simp [degreeVector] at t
    · cases b <;> cases c <;> simp [degreeVector,hij] at t
  have ne (i : ι) (b : Bool) : degreeVector (some (i,b)) ≠ degreeVector none := by
    intro h
    cases b <;> simpa [degreeVector] using congrFun h i
  rintro (_|⟨i,b⟩) (_|⟨j,c⟩) h
  · rfl
  · exact False.elim (ne _ _ h.symm)
  · exact False.elim (ne _ _ h)
  · exact e _ _ _ _ h

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [Fintype ι] {D : Datum k ι} (π : U D →ₐc[k] H) {l : ℕ}
    (hq : IsPrimitiveRoot D.q l) (hd : ∀ i, (D.d i).Coprime l)
    (det : l.Coprime D.A.det.natAbs) (odd : Odd l) (hl : 1 < l)

def directionWeight (D : Datum k ι) (a : Direction ι) (i : ι) : k :=
  ((D.param i ^ ((D.A *ᵥ degreeVector a) i) : kˣ) : k)

include hq hd det odd hl in
theorem directionWeight_injective : Function.Injective (directionWeight D) := by
  intro a b he
  have h : ∀ i, (l : ℤ) ∣ (degreeVector a - degreeVector b) i := by
    apply toral_separation hq hd det
    intro i
    rw [Matrix.mulVec_sub,Pi.sub_apply,zpow_sub,mul_inv_eq_one.mpr (Units.ext (congrFun he i))]
    rfl
  apply degreeVector_injective
  ext i
  apply sub_eq_zero.mp
  change (degreeVector a - degreeVector b) i = 0
  by_contra ne
  have hle := Int.natAbs_le_of_dvd_ne_zero (h i) ne
  have ha := abs_le.mp (degreeVector_small a i)
  have hb := abs_le.mp (degreeVector_small b i)
  rw [Pi.sub_apply] at hle
  obtain ⟨n,rfl⟩ := odd
  omega

def direction (D : Datum k ι) : Direction ι → U D
  | none => 1
  | some (j,true) => E D j
  | some (j,false) => F D j

theorem direction_action (D : Datum k ι) (a : Direction ι) (i : ι) :
    K D i * direction D a = directionWeight D a i • (direction D a * K D i) := by
  rcases a with _ | ⟨j,_|_⟩
  · simp [direction,directionWeight,degreeVector]
  · simp only [direction,directionWeight,degreeVector,Matrix.mulVec_neg,
      Matrix.mulVec_single_one,Pi.neg_apply,Matrix.col_apply,zpow_neg,Units.val_inv_eq_inv_val]
    exact K_mul_F D i j
  · simp only [direction,directionWeight,degreeVector,Matrix.mulVec_single_one,Matrix.col_apply]
    exact K_mul_E D i j

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional k H] in
theorem direction_skew (a : Direction ι) (ha : a ≠ none) :
    ∃ s t : GroupLike k H, IsSkewPrimitiveElem k s.val t.val (π (direction D a)) := by
  rcases a with _|⟨i,_|_⟩
  · contradiction
  · have e := (isSkewPrimitive_F D i).map π
    rw [map_one] at e
    have z : IsGroupLikeElem k (Kinv D i) :=
      ⟨counit_gen D (.Kinv i),comul_gen D (.Kinv i)⟩
    exact ⟨⟨_,z.map π⟩,1,e⟩
  · have e := (isSkewPrimitive_E D i).map π
    rw [map_one] at e
    exact ⟨1,toral π i,e⟩

variable (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan)
    (conn : D.A.IsIndecomposable) (powK : ∀ i, π (K D i)^l = 1)
    {B : Type u} [Ring B] [HopfAlgebra k B] (f : H →ₐc[k] B)
    (nontriv : f.toAlgHom ≠ (Algebra.ofId k B).comp (Bialgebra.counitAlgHom k H))

def layerVector (v : Direction ι × GroupLike k H) : H :=
  v.2.val * π (direction D v.1)

def layer : Submodule k H := Submodule.span k (Set.range (layerVector π))

include surj fin conn powK nontriv hq hd det odd hl

theorem layer_independent : LinearIndependent k (f ∘ layerVector π) := by
  let u := f.comp π
  have hu : u.toAlgHom ≠ (Algebra.ofId k B).comp (Bialgebra.counitAlgHom k (U D)) := by
    intro he
    apply nontriv
    ext x
    obtain ⟨x,rfl⟩ := surj x
    change u x = algebraMap k B (counit (R := k) (π x))
    rw [CoalgHomClass.counit_comp_apply]
    exact AlgHom.congr_fun he x
  have hv (i : ι) := roots_survive u hq hd fin conn odd hl
    (fun j => by rw [BialgHom.comp_apply,← map_pow,powK,map_one]) hu i
  let g (x : GroupLike k H) : GroupLike k B := ⟨_,x.isGroupLikeElem_val.map f⟩
  have gi : Function.Injective g := fun x y eq =>
    toral_faithful π surj hq hd det f powK (fun i => (hv i).1) (congrArg GroupLike.val eq)
  let X (a : Direction ι) := u (direction D a)
  have e : f ∘ layerVector π =
      fun v : Direction ι × GroupLike k H => (g v.2).val * X v.1 := by
    funext v; exact map_mul f _ _
  rw [e]
  have unit : X none = 1 := map_one u
  let T (i : ι) := LinearMap.mulRight k (u (Kinv D i)) ∘ₗ LinearMap.mulLeft k (u (K D i))
  refine translates_independent g gi X ?_ none unit ?_ T
    (directionWeight_injective hq hd det odd hl) ?_
  · have : Nontrivial B := Bialgebra.nontrivial k
    rintro (_|⟨i,_|_⟩)
    · rw [unit]; exact one_ne_zero
    · exact (hv i).2
    · exact (hv i).1
  · intro a ha
    obtain ⟨s,t,hs⟩ := direction_skew π a ha
    refine ⟨g s,g t,hs.map f,fun x => ⟨x*t,GroupLike.val_injective ?_⟩⟩
    exact (map_mul f _ _).symm
  · intro a x i
    have c : u (K D i) * (g x).val = (g x).val * u (K D i) := by
      change f (toral π i).val * f x.val = f x.val * f (toral π i).val
      rw [← map_mul,← map_mul,← GroupLike.val_mul,← GroupLike.val_mul,toral_abelian π surj]
    have r := congrArg u (direction_action D a i)
    rw [map_mul,map_smul,map_mul] at r
    change u (K D i) * ((g x).val * u (direction D a)) * u (Kinv D i) = _
    rw [← mul_assoc,c,mul_assoc (g x).val,r,mul_smul_comm,smul_mul_assoc,mul_assoc,mul_assoc,
      ← map_mul,K_mul_Kinv,map_one,mul_one]

theorem layer_injective : Set.InjOn f (layer π) :=
  injOn_span_of_independent f.toLinearMap _ (layer_independent π hq hd det odd hl surj fin conn powK f nontriv)

theorem simple_of_layer (cover : coalgebraCoradicalFiltration k H 1 ≤ layer π) :
    Function.Injective f :=
  injective_of_injOn_coradical_one k f.toCoalgHom
    ((layer_injective π hq hd det odd hl surj fin conn powK f nontriv).mono cover)

end CatLib.QuantumGroup
