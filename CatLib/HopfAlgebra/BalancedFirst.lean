/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:15:12 +08:00
-/
module

public import CatLib.HopfAlgebra.BalancedCoalgebra
public import CatLib.HopfAlgebra.SkewTensor

/-! # The first coradical stage of a balanced product -/

@[expose] public section
noncomputable section
namespace CatLib.TriangularDecomposition
open Coalgebra WithConv GroupLikeTensor
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k]

variable {T P N : Type*} [Ring T] [HopfAlgebra k T] [Ring P] [HopfAlgebra k P]
    [Ring N] [HopfAlgebra k N] (u : SplitTorus k T P) (v : SplitTorus k T N)

variable (p : Space u v →ₗc[k] P) (n : Space u v →ₗc[k] N)

theorem first_balanced (pt : IsPointedCoalgebra k (Space u v))
    (hp : p.comp (quotient u v) = product (CoalgHom.id k P) (u.s.comp v.r).toCoalgHom)
    (hn : n.comp (quotient u v) = product (v.s.comp u.r).toCoalgHom (CoalgHom.id k N))
    (gp : ∀ g : GroupLike k (Space u v), p g.val = u.s (v.r (n g.val)))
    (gn : ∀ g : GroupLike k (Space u v), n g.val = v.s (v.r (n g.val)))
    {x : Space u v} (hx : x ∈ coalgebraCoradicalFiltration k (Space u v) 1) :
    x = quotient u v (p x ⊗ₜ[k] 1) - quotient u v (u.s (v.r (n x)) ⊗ₜ[k] 1) +
      quotient u v (1 ⊗ₜ[k] n x) := by
  let r := cv (v.r.toCoalgHom.comp n)
  let s := u.s.toAlgHom.convPostcomp r
  let a := cv p - s
  let b := reduce v n - 1
  have ha (g : GroupLike k (Space u v)) : a.ofConv g.val = 0 :=
    sub_eq_zero.mpr (gp g)
  have hb (g : GroupLike k (Space u v)) : b.ofConv g.val = 0 := by
    apply sub_eq_zero.mpr
    let t := (v.s.comp v.r).toCoalgHom.comp n
    change (anti t * cv n).ofConv _ = _
    rw [← anti_left t]
    change (anti t * cv n).ofConv g.val = (anti t * cv t).ofConv g.val
    rw [LinearMap.convMul_apply,LinearMap.convMul_apply,
      g.isGroupLikeElem_val.comul_eq_tmul_self,TensorProduct.map_tmul,TensorProduct.map_tmul]
    change LinearMap.mul' k N (_ ⊗ₜ[k] n g.val) = LinearMap.mul' k N (_ ⊗ₜ[k] v.s (v.r (n g.val)))
    rw [← gn]
  have z : mix u v a b x = 0 := by
    unfold mix
    rw [TaftWilson.coradical_one_eq_span pt] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      rcases h with ⟨g,rfl⟩|⟨g,h,w⟩
      · rw [g.isGroupLikeElem_val.comul_eq_tmul_self,TensorProduct.map_tmul,ha,
          TensorProduct.zero_tmul,map_zero]
      · rw [w.comul_eq_tmul_add_tmul,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
          ha,hb,TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,map_zero]
    | zero => simp
    | add _ _ _ _ i j => rw [map_add,map_add,map_add,i,j,add_zero]
    | smul _ _ _ i => rw [map_smul,map_smul,map_smul,i,smul_zero]
  have e : mix u v s (reduce v n) x = quotient u v (1 ⊗ₜ[k] n x) := by
    have h := shift u v (1 : WithConv (Space u v →ₗ[k] P)) r (reduce v n) x
    rw [one_mul,show v.s.toAlgHom.convPostcomp r * reduce v n = cv n from restore v n,
      mix_left] at h
    exact h
  have exp : mix u v a b x =
      (mix u v (cv p) (reduce v n) x - mix u v (cv p) 1 x) -
      (mix u v s (reduce v n) x - mix u v s 1 x) := by
    unfold mix
    generalize comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => simp only [map_add,i,j]; abel
    | tmul _ _ => simp only [a,b,ofConv_sub,TensorProduct.map_tmul,LinearMap.sub_apply,
        TensorProduct.sub_tmul,TensorProduct.tmul_sub,map_sub]; abel
  rw [exp,recover u v p n hp hn,e,mix_right,mix_right,sub_eq_zero,sub_eq_iff_eq_add] at z
  exact z.trans (by change _ = _ - quotient u v (s.ofConv x ⊗ₜ[k] 1) + _; abel)

theorem first_image {A B : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B)
    {x : A} (hx : x ∈ TaftWilson.firstSpan k A) :
    f x ∈ coalgebraCoradicalFiltration k B 1 := by
  apply TaftWilson.firstSpan_le
  induction hx using Submodule.span_induction with
  | mem x h =>
    apply Submodule.subset_span
    rcases h with ⟨g,rfl⟩|⟨g,t,s⟩
    · exact Or.inl ⟨⟨_,g.isGroupLikeElem_val.map f⟩,rfl⟩
    · exact Or.inr ⟨⟨_,g.isGroupLikeElem_val.map f⟩,⟨_,t.isGroupLikeElem_val.map f⟩,s.map f⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul _ _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i

theorem first_of_split [IsAlgClosed k] [FiniteDimensional k P] [FiniteDimensional k N]
    (gp : SkewGeneration.generated (⊤ : Submonoid (GroupLike k P)) = ⊤)
    (gn : SkewGeneration.generated (⊤ : Submonoid (GroupLike k N)) = ⊤)
    (tp : ∀ g : GroupLike k P, u.s (u.r g.val) = g.val)
    (tn : ∀ g : GroupLike k N, v.s (v.r g.val) = g.val)
    (M : Submodule k (Space u v))
    (a : ∀ x ∈ coalgebraCoradicalFiltration k P 1, quotient u v (x ⊗ₜ[k] 1) ∈ M)
    (b : ∀ y ∈ coalgebraCoradicalFiltration k N 1, quotient u v (1 ⊗ₜ[k] y) ∈ M) :
    coalgebraCoradicalFiltration k (Space u v) 1 ≤ M := by
  obtain ⟨p,hp⟩ := lift_product u v (BialgHom.id k P) (u.s.comp v.r) (by simp [v.retract])
  obtain ⟨n,hn⟩ := lift_product u v (v.s.comp u.r) (BialgHom.id k N) (by simp [u.retract])
  have gen := SkewGeneration.tensor gp gn
  have pt := SkewGeneration.quotient_pointed _ (quotient_surj u v) gen
  have fixed (g : GroupLike k (Space u v)) :
      p g.val = u.s (v.r (n g.val)) ∧ n g.val = v.s (v.r (n g.val)) := by
    obtain ⟨z,_,e⟩ := SkewGeneration.quotient_groupLike _ (quotient_surj u v) gen g
    obtain ⟨x,y,h⟩ := factors z.isGroupLikeElem_val
    rw [← e,h,← CoalgHom.comp_apply,← CoalgHom.comp_apply,hp,hn]
    change x.val * u.s (v.r y.val) = u.s (v.r (v.s (u.r x.val) * y.val)) ∧
      v.s (u.r x.val) * y.val = v.s (v.r (v.s (u.r x.val) * y.val))
    rw [map_mul,v.retract,map_mul,map_mul,tp,tn]
    exact ⟨rfl,rfl⟩
  intro x hx
  have eq := first_balanced u v p n pt hp hn (fun g => (fixed g).1) (fun g => (fixed g).2) hx
  rw [TaftWilson.coradical_one_eq_span pt] at hx
  exact eq.symm ▸ M.add_mem (M.sub_mem (a _ (first_image p hx))
    (a _ (first_image ((u.s.comp v.r).toCoalgHom.comp n) hx))) (b _ (first_image n hx))

end CatLib.TriangularDecomposition
