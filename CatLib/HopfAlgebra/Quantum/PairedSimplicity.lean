/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:17:58 +08:00
-/
module

public import CatLib.HopfAlgebra.BalancedFirst
public import CatLib.HopfAlgebra.Quantum.BorelPairing

/-! # Simplicity of finite quantum groups with paired Borel subalgebras -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel
open Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} {π : U D →ₐc[k] H}
local notation "Γ" => GroupLike k H

namespace Side
variable {B : Type*} [Ring B] [HopfAlgebra k B] {sign : Bool} (s : Side π sign B)

def group (g : Γ) : GroupLike k B :=
  ⟨s.torus g,(MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) g).map s.split.s⟩

theorem fixed (g : GroupLike k B) : s.split.s (s.split.r g.val) = g.val := by
  let h : Γ := ⟨_,g.isGroupLikeElem_val.map s.incl⟩
  have e : s.split.s (MonoidAlgebra.of k (Γ) h) = g.val := s.inj (s.torus_val h)
  rw [← e,s.split.retract]

theorem skew {x : B} {g h : Γ} (e : IsSkewPrimitiveElem k g.val h.val (s.incl x)) :
    IsSkewPrimitiveElem k (s.group g).val (s.group h).val x := by
  apply IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul
    (s.group g).isGroupLikeElem_val.counit_eq_one (s.group h).isGroupLikeElem_val.counit_eq_one
  have inj : Function.Injective (TensorProduct.map s.incl.toLinearMap s.incl.toLinearMap) := by
    rw [← LinearMap.lTensor_comp_rTensor]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _ s.inj).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ s.inj)
  apply inj
  rw [map_add,TensorProduct.map_tmul,TensorProduct.map_tmul]
  refine (CoalgHomClass.map_comp_comul_apply s.incl x).trans (e.comul_eq_tmul_add_tmul.trans ?_)
  change _ = s.incl (s.torus g) ⊗ₜ[k] s.incl x + s.incl x ⊗ₜ[k] s.incl (s.torus h)
  rw [torus_val,torus_val]

theorem root_skew (i : ι) : ∃ g h : GroupLike k B,
    IsSkewPrimitiveElem k g.val h.val (s.root i) := by
  obtain ⟨g,h,e⟩ := direction_skew π (some (i,sign)) (by simp)
  rw [← s.simple] at e
  exact ⟨_,_,s.skew e⟩

include s in
theorem generated_top : generated (⊤ : Submonoid (GroupLike k B)) = ⊤ := by
  apply top_unique
  rw [← s.generate]
  apply Algebra.adjoin_le
  rintro _ (⟨g,rfl⟩|⟨i,rfl⟩)
  · exact ⟨0,Degree.torus (s.group g) trivial⟩
  · obtain ⟨g,h,e⟩ := s.root_skew i
    exact ⟨1,Degree.skew (G := ⊤) g h trivial trivial e⟩

def vec (v : GroupLike k H × Option ι) : B :=
  s.torus v.1 * v.2.elim 1 s.root

theorem vec_image (v : GroupLike k H × Option ι) :
    s.incl (s.vec v) = layerVector π (halfIndex sign v) := by
  rcases v with ⟨g,_|i⟩ <;> simp [vec,torus_val,layerVector,halfIndex,s.simple,direction]

theorem vec_mem (v : GroupLike k H × Option ι) :
    s.vec v ∈ coalgebraCoradicalFiltration k B 1 := by
  apply TaftWilson.firstSpan_le
  apply Submodule.subset_span
  rcases v with ⟨g,_|i⟩
  · exact Or.inl ⟨s.group g,by simp [vec,group]⟩
  obtain ⟨a,b,e⟩ := s.root_skew i
  let t := s.group g
  refine Or.inr ⟨t*a,t*b,?_⟩
  change IsSkewPrimitiveElem k _ _ (t.val * s.root i)
  apply IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul
    (t*a).isGroupLikeElem_val.counit_eq_one (t*b).isGroupLikeElem_val.counit_eq_one
  rw [Bialgebra.comul_mul,t.isGroupLikeElem_val.comul_eq_tmul_self,e.comul_eq_tmul_add_tmul,
    mul_add,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  rfl

variable {C : Type*} [Ring C] [HopfAlgebra k C] {other : Bool}
    (t : Side π other C) [FiniteDimensional k H] [FiniteDimensional k B] [Finite ι]

include t in
theorem first (surj : Function.Surjective π) (hw : ∀ i, D.w i i ≠ 1)
    (e : C ≃ₐ[k] WithConv (B →ₗ[k] k)) (li : LinearIndependent k (layerVector π)) :
    coalgebraCoradicalFiltration k B 1 = Submodule.span k (Set.range s.vec) := by
  have : Finite (GroupLike k H) := finite_groupLike k H
  have hv : LinearIndependent k s.vec := by
    apply LinearIndependent.of_comp s.incl.toLinearMap
    have h : s.incl.toLinearMap ∘ s.vec = layerVector π ∘ halfIndex sign := funext s.vec_image
    rw [h]
    exact li.comp _ (halfIndex_injective sign)
  let d := presentation t surj hw (fun _ h => vanishes s.generated_top (fun g _ => h g)) e
  have eq := image_eq_span (LinearMap.id (R := k) (M := B)) s.vec hv
    (fun i => ⟨_,s.vec_mem i,rfl⟩) d
  rwa [Submodule.map_id] at eq

end Side

variable {P N : Type*} [Ring P] [HopfAlgebra k P] [Ring N] [HopfAlgebra k N]
    (pos : Side π true P) (neg : Side π false N)

def lifted : Direction ι × GroupLike k H → Space pos.split neg.split
  | (none,g) => quotient pos.split neg.split (pos.torus g ⊗ₜ[k] 1)
  | (some (i,true),g) => quotient pos.split neg.split (pos.vec (g,some i) ⊗ₜ[k] 1)
  | (some (i,false),g) => quotient pos.split neg.split (1 ⊗ₜ[k] neg.vec (g,some i))

theorem lifted_pos (w : GroupLike k H × Option ι) :
    lifted pos neg (halfIndex true w) = quotient pos.split neg.split (pos.vec w ⊗ₜ[k] 1) := by
  rcases w with ⟨g,_|i⟩
  · simp [lifted,halfIndex,Side.vec]
  · rfl

theorem lifted_neg (w : GroupLike k H × Option ι) :
    lifted pos neg (halfIndex false w) = quotient pos.split neg.split (1 ⊗ₜ[k] neg.vec w) := by
  rcases w with ⟨g,_|i⟩
  · have e := balance pos.split neg.split 1 (MonoidAlgebra.of k (Γ) g) 1
    rw [one_mul,mul_one] at e
    simp only [halfIndex,Option.map_none,lifted,Side.vec,Option.elim_none,mul_one]
    exact e
  · rfl

theorem lifted_image (m : Space pos.split neg.split →ₗc[k] H)
    (hm : m.comp (quotient pos.split neg.split) =
      product pos.incl.toCoalgHom neg.incl.toCoalgHom) :
    m.toLinearMap ∘ lifted pos neg = layerVector π := by
  have h (x : P) (y : N) : m (quotient pos.split neg.split (x ⊗ₜ[k] y)) =
      pos.incl x * neg.incl y := DFunLike.congr_fun hm (x ⊗ₜ[k] y)
  have a (w : GroupLike k H × Option ι) :
      m (lifted pos neg (halfIndex true w)) = layerVector π (halfIndex true w) := by
    rw [lifted_pos,h,map_one,mul_one,pos.vec_image]
  have b (w : GroupLike k H × Option ι) :
      m (lifted pos neg (halfIndex false w)) = layerVector π (halfIndex false w) := by
    rw [lifted_neg,h,map_one,one_mul,neg.vec_image]
  funext w
  rcases w with ⟨_|⟨i,_|_⟩,g⟩
  · exact a (g,none)
  · exact b (g,some i)
  · exact a (g,some i)

variable [IsAlgClosed k] [FiniteDimensional k H] [FiniteDimensional k P] [FiniteDimensional k N]

theorem first_lifted [Finite ι] (surj : Function.Surjective π) (hw : ∀ i, D.w i i ≠ 1)
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    (li : LinearIndependent k (layerVector π)) :
    coalgebraCoradicalFiltration k (Space pos.split neg.split) 1 ≤
      Submodule.span k (Set.range (lifted pos neg)) := by
  apply first_of_split _ _ pos.generated_top neg.generated_top pos.fixed neg.fixed
  · rw [pos.first neg surj hw ep li]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w,rfl⟩ := h
      exact Submodule.subset_span ⟨_,lifted_pos pos neg w⟩
    | zero => simp
    | add _ _ _ _ i j => rw [TensorProduct.add_tmul,map_add]; exact Submodule.add_mem _ i j
    | smul _ _ _ i => rw [TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul]; exact Submodule.smul_mem _ _ i
  · rw [neg.first pos surj hw en li]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w,rfl⟩ := h
      exact Submodule.subset_span ⟨_,lifted_neg pos neg w⟩
    | zero => simp
    | add _ _ _ _ i j => rw [TensorProduct.tmul_add,map_add]; exact Submodule.add_mem _ i j
    | smul _ _ _ i => rw [TensorProduct.tmul_smul,map_smul]; exact Submodule.smul_mem _ _ i


/-- Toral balancing accounts for the full multiplication kernel. -/
theorem kernel_eq [Finite ι] (surj : Function.Surjective π) (hw : ∀ i, D.w i i ≠ 1)
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    (li : LinearIndependent k (layerVector π)) :
    (product pos.incl.toCoalgHom neg.incl.toCoalgHom).toLinearMap.ker =
      TriangularDecomposition.relations pos.split neg.split := by
  obtain ⟨m,hm⟩ := lift_product pos.split neg.split pos.incl neg.incl
    (fun t => (pos.toral t).trans (neg.toral t).symm)
  have h := lifted_image pos neg m hm
  have i := injOn_span_of_independent m.toLinearMap (lifted pos neg) (h.symm ▸ li)
  have inj := injective_of_injOn_coradical_one k m
    (i.mono (first_lifted pos neg surj hw ep en li))
  rw [← hm]
  ext x
  change m (quotient pos.split neg.split x) = 0 ↔ _
  rw [← map_zero m,inj.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

include pos neg in
/-- Theorem 5.1 without assumptions about the product, its kernel, projections
or the coradical filtration. -/
theorem simple_paired [Fintype ι] [DecidableEq ι]
    (ep : N ≃ₐ[k] WithConv (P →ₗ[k] k)) (en : P ≃ₐ[k] WithConv (N →ₗ[k] k))
    {l : ℕ} (hq : IsPrimitiveRoot D.q l) (hd : ∀ i, (D.d i).Coprime l)
    (det : l.Coprime D.A.det.natAbs) (odd : Odd l) (hl : 1 < l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L)
    (nontriv : f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H)) :
    Function.Injective f := by
  have li := LinearIndependent.of_comp f.toLinearMap
    (layer_independent π hq hd det odd hl surj fin conn powK f nontriv)
  have hw (i : ι) := (diagonal_primitive D hq odd i (hd i)).ne_one hl
  exact simple_of_pairing pos neg ep en (kernel_eq pos neg surj hw ep en li).le
    hq hd det odd hl surj fin conn powK f nontriv

end CatLib.QuantumGroup.Borel
