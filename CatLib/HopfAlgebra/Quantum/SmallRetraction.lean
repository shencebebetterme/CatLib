/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:56:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallTriangular
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Splitting a triangular Hopf extension

An element x with Δx = g ⊗ x modulo H ⊗ W gives a free left K-summand
modulo W. Convolution with the antipode detects every coefficient of
a putative relation. A maximal partial complement then gives a splitting
without a finite-dimensionality assumption on either algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfTriangular
open Coalgebra HopfAlgebra TensorProduct WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable {K : Subalgebra k H} (hK : IsHopfSubalgebra K)
local notation "B" => K.toSubmodule

include hK

private theorem comul_right {a : H} (ha : a ∈ K) : comul a ∈ rightSpace B := by
  obtain ⟨u,hu⟩ := hK.comul_mem _ ha
  change Algebra.TensorProduct.map K.val K.val u = comul a at hu
  rw [← hu]
  clear hu
  induction u with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul a b => rw [Algebra.TensorProduct.map_tmul]; exact right_mem _ b.property

private theorem coefficient (φ : Module.Dual k H) (g : Kˣ) :
    ∃ P : H →ₗ[k] H, (∀ z, P z ∈ K) ∧
      ∀ a ∈ K, ∀ x : H,
        LinearMap.mul' k H (TensorProduct.map P LinearMap.id
          (comul a * (((g : K) : H) ⊗ₜ[k] x))) = φ a • x := by
  let ψ := toConv ((Algebra.linearMap k H) ∘ₗ φ) * toConv (antipode k)
  have ψmem (a : H) (ha : a ∈ K) : ψ a ∈ K := by
    unfold ψ
    rw [LinearMap.convMul_apply]
    obtain ⟨u,hu⟩ := hK.comul_mem _ ha
    change Algebra.TensorProduct.map K.val K.val u = comul a at hu
    rw [← hu]
    clear hu
    induction u with
    | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      exact K.mul_mem (K.algebraMap_mem _) (hK.antipode_mem _ b.property)
  obtain ⟨r,hr⟩ := K.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := ψ.ofConv ∘ₗ K.val.toLinearMap ∘ₗ r ∘ₗ LinearMap.mulRight k (((g⁻¹ : Kˣ) : K) : H)
  have pg (a : K) : P (a * ((g : K) : H)) = ψ a := by
    have h : ((g : K) : H) * (((g⁻¹ : Kˣ) : K) : H) = 1 :=
      congrArg Subtype.val g.val_inv
    change ψ (K.val (r (a * ((g : K) : H) * (((g⁻¹ : Kˣ) : K) : H)))) = _
    rw [mul_assoc, h, mul_one, show r a = a from LinearMap.congr_fun hr a]
    rfl
  refine ⟨P, fun a => ψmem _ (r _).property, fun a ha x => ?_⟩
  have h : (ψ * toConv (LinearMap.id : H →ₗ[k] H)) a * x = φ a • x := by
    unfold ψ
    rw [mul_assoc, LinearMap.antipode_mul_id, mul_one]
    exact (Algebra.smul_def _ _).symm
  refine Eq.trans ?_ h
  rw [LinearMap.convMul_apply]
  obtain ⟨u,hu⟩ := hK.comul_mem _ ha
  change Algebra.TensorProduct.map K.val K.val u = comul a at hu
  rw [← hu]
  clear hu
  induction u with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, mul_assoc]
    exact congrArg (· * (K.val b * x)) (pg a)

def CoidealModule (K : Subalgebra k H) (W : Submodule k H) : Prop :=
  (∀ a ∈ K, ∀ y ∈ W, a*y ∈ W) ∧ (∀ y ∈ W, comul y ∈ rightSpace W)

private theorem free_modulo {W : Submodule k H} (hw : CoidealModule K W)
    (x : H) (g : Kˣ) (hx : comul x - ((g : K) : H) ⊗ₜ[k] x ∈ rightSpace W)
    (nx : x ∉ W) {a : H} (ha : a ∈ K) (he : a*x ∈ W) : a = 0 := by
  have h := hw.2 _ he
  have d := right_mul (U := B) (W := W) hw.1 (comul_right hK ha) hx
  rw [Bialgebra.comul_mul] at h
  rw [mul_sub] at d
  have m := (rightSpace W).sub_mem h d
  rw [sub_sub_cancel] at m
  apply (Module.forall_dual_apply_eq_zero_iff k a).mp
  intro φ
  obtain ⟨P,pm,pe⟩ := coefficient hK φ g
  by_contra ne
  apply nx
  rw [← W.smul_mem_iff ne, ← pe a ha x]
  generalize comul (R := k) a * (((g : K) : H) ⊗ₜ[k] x) = z at m ⊢
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | smul c _ _ h => rw [map_smul, map_smul]; exact W.smul_mem _ h
  | mem z hz =>
    obtain ⟨u,v,hv,rfl⟩ := hz
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact hw.1 _ (pm u) v hv

private def Partial (K : Subalgebra k H) (V : Submodule k H) : Prop :=
  Disjoint K.toSubmodule V ∧ (∀ a ∈ K, ∀ x ∈ V, a*x ∈ V) ∧
    ∀ x ∈ V, comul x ∈ rightSpace (K.toSubmodule ⊔ V)

private theorem module_sup {V : Submodule k H} (h : Partial K V) :
    CoidealModule K (B ⊔ V) := by
  constructor
  · intro a ha z hz
    obtain ⟨b,hb,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_, K.mul_mem ha hb, _, h.2.1 _ ha _ hy, rfl⟩
  · intro z hz
    obtain ⟨b,hb,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact add_mem (right_mono le_sup_left (comul_right hK hb)) (h.2.2 y hy)

private theorem extend {V : Submodule k H} (h : Partial K V)
    (x : H) (g : Kˣ) (hx : comul x - ((g : K) : H) ⊗ₜ[k] x ∈ rightSpace (B ⊔ V))
    (nx : x ∉ B ⊔ V) :
    Partial K (V ⊔ (B).map (LinearMap.mulRight k x)) := by
  let T := (B).map (LinearMap.mulRight k x)
  have xm : x ∈ T := ⟨1,K.one_mem,one_mul _⟩
  have st : ∀ a ∈ K, ∀ y ∈ V ⊔ T, a*y ∈ V ⊔ T := by
    intro a ha y hy
    obtain ⟨v,hv,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [LinearMap.mulRight_apply, mul_add, ← mul_assoc]
    exact Submodule.mem_sup.mpr ⟨_, h.2.1 a ha v hv, _, ⟨a*b,K.mul_mem ha hb,rfl⟩,rfl⟩
  refine ⟨Submodule.disjoint_def.mpr ?_, st, ?_⟩
  · intro a ha hv
    obtain ⟨y,hy,_,⟨b,hb,rfl⟩,e⟩ := Submodule.mem_sup.mp hv
    rw [LinearMap.mulRight_apply] at e
    have m : b*x ∈ B ⊔ V := Submodule.mem_sup.mpr ⟨a,ha,-y,V.neg_mem hy,by
      rw [← e, add_right_comm, add_neg_cancel, zero_add]⟩
    rw [free_modulo hK (module_sup hK h) x g hx nx hb m, zero_mul, add_zero] at e
    exact Submodule.disjoint_def.mp h.1 _ ha (e ▸ hy)
  · intro z hz
    obtain ⟨y,hy,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    rw [LinearMap.mulRight_apply, map_add, Bialgebra.comul_mul]
    have le : B ⊔ V ≤ B ⊔ (V ⊔ T) := sup_le_sup_left le_sup_left _
    refine add_mem (right_mono le (h.2.2 _ hy)) ?_
    refine right_mul (U := B) (V := B ⊔ (V ⊔ T)) ?_ (comul_right hK hb) ?_
    · intro a ha z hz
      obtain ⟨b,hb,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
      rw [mul_add]
      exact Submodule.mem_sup.mpr ⟨_, K.mul_mem ha hb, _, st _ ha _ hy, rfl⟩
    · have e := add_mem (right_mono le hx)
        (right_mem ((g : K) : H) (show x ∈ B ⊔ (V ⊔ T) from
          Submodule.mem_sup_right (Submodule.mem_sup_right xm)))
      rwa [sub_add_cancel] at e

omit hK in
private theorem exists_maximal (K : Subalgebra k H) : ∃ V, Maximal (Partial K) V := by
  refine zorn_le₀ {V | Partial K V} fun c hc chain => ?_
  rcases c.eq_empty_or_nonempty with rfl | hne
  · refine ⟨⊥, ⟨disjoint_bot_right, ?_, ?_⟩, by simp⟩
    · simp
    · simp
  have mem {x : H} : x ∈ sSup c ↔ ∃ V ∈ c, x ∈ V :=
    Submodule.mem_sSup_of_directed hne chain.directedOn
  refine ⟨sSup c, ⟨Submodule.disjoint_def.mpr ?_, ?_, ?_⟩, fun _ => le_sSup⟩
  · intro x hx hv
    obtain ⟨V,hV,hxV⟩ := mem.mp hv
    exact Submodule.disjoint_def.mp (hc hV).1 _ hx hxV
  · intro a ha x hx
    obtain ⟨V,hV,hxV⟩ := mem.mp hx
    exact le_sSup hV ((hc hV).2.1 _ ha _ hxV)
  · intro x hx
    obtain ⟨V,hV,hxV⟩ := mem.mp hx
    exact right_mono (sup_le_sup_left (le_sSup hV) _) ((hc hV).2.2 _ hxV)

theorem exists_retraction (gen : hull K = ⊤) :
    ∃ p : H →ₗ[k] H, (∀ a, p a ∈ K) ∧ p 1 = 1 ∧ ∀ y ∈ K, ∀ a, p (y*a) = y*p a := by
  obtain ⟨V,hv⟩ := exists_maximal K
  have sat : Saturated K (B ⊔ V) := by
    intro x g hx
    by_contra nx
    have h := hv.2 (extend hK hv.1 x g hx nx) le_sup_left
    exact nx (Submodule.mem_sup_right (h (Submodule.mem_sup_right ⟨1,K.one_mem,one_mul _⟩)))
  have c : IsCompl B V := ⟨hv.1.1, codisjoint_iff.mpr (top_unique
    (gen ▸ (sInf_le (s := {W | Saturated K W}) sat : hull K ≤ B ⊔ V)))⟩
  refine ⟨(B).projection V c, Submodule.projection_apply_mem c,
    Submodule.projection_apply_of_mem_left c K.one_mem, ?_⟩
  intro y hy x
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show x ∈ B ⊔ V by rw [c.sup_eq_top]; trivial)
  rw [mul_add, map_add, map_add, Submodule.projection_apply_of_mem_left c ha,
    Submodule.projection_apply_of_mem_right c hb,
    Submodule.projection_apply_of_mem_left c (K.mul_mem hy ha),
    Submodule.projection_apply_of_mem_right c (hv.1.2.1 _ hy _ hb), add_zero, add_zero]

end CatLib.HopfTriangular
