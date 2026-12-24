/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:27:57 +08:00
-/
module

public import CatLib.HopfAlgebra.RelativeHopfFree
public import CatLib.HopfAlgebra.LeftCoactionSubquotient
public import CatLib.LinearAlgebra.FreeFiltration

/-! # Nichols–Zoeller freeness without a dimension bound on the relative module

Finite relative submodules are obtained by closing the coefficient space
of a vector under B. In each quotient the same construction gives a
free submodule, so a basis with stable span can be extended.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeHopfModule
open Coalgebra WithConv Submodule
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k B H M N : Type*} [Field k] [Ring B] [Ring H] [HopfAlgebra k B] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]
  (f : B →ₐc[k] H) (δ : LeftCoaction k H M)

theorem naturality (u : M →ₗ[B] N) (t : B ⊗[k] B) (x : H ⊗[k] M) :
    (u.restrictScalars k).lTensor H (action f t x) =
      action f t ((u.restrictScalars k).lTensor H x) := by
  induction x with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a y =>
    induction t with
    | add s t hs ht => simp only [map_add,LinearMap.add_apply,hs,ht]
    | tmul b c => simp only [action_tmul,LinearMap.lTensor_tmul,
        LinearMap.restrictScalars_apply,map_smul]

def Stable (P : Submodule B M) : Prop :=
  ∀ a x, x ∈ P → δ.coeff a x ∈ P

theorem stable_smul (h : Compatible f δ) (P : Submodule B M)
    (x : M) (hx : ∀ a, δ.coeff a x ∈ P) (b : B) (a : H →ₗ[k] k) :
    δ.coeff a (b • x) ∈ P := by
  rw [LeftCoaction.coeff,LinearMap.comp_apply,h]
  generalize comul (R := k) b = t
  induction t with
  | add s t hs ht => rw [map_add,LinearMap.add_apply,map_add]; exact P.add_mem hs ht
  | tmul c d =>
    let l := a.comp (LinearMap.mulLeft k (f c))
    have eq (z : H ⊗[k] M) : CatLib.contractLeft M a (action f (c ⊗ₜ[k] d) z) =
        d • CatLib.contractLeft M l z := by
      induction z with
      | add u v hu hv => simp only [map_add,hu,hv,smul_add]
      | tmul r y => rw [action_tmul,contractLeft_tmul,contractLeft_tmul,smul_comm]; rfl
    rw [eq]
    exact P.smul_mem d (hx l)

omit [Module B M] [IsScalarTower k B M] in
def orbit (x : M) : (H →ₗ[k] k) →ₗ[k] M where
  toFun a := δ.coeff a x
  map_add' a b := by
    simp only [LeftCoaction.coeff,LinearMap.comp_apply]
    generalize δ.coact x = z
    induction z <;> simp_all [add_smul,add_add_add_comm]
  map_smul' r a := by
    simp only [LeftCoaction.coeff,LinearMap.comp_apply,RingHom.id_apply]
    generalize δ.coact x = z
    induction z <;> simp_all [mul_smul,smul_add]

theorem exists_finite_stable [FiniteDimensional k B] [FiniteDimensional k H]
    (h : Compatible f δ) (x : M) :
    ∃ P : Submodule B M, x ∈ P ∧ FiniteDimensional k P ∧ Stable δ P := by
  let U := (orbit δ x).range
  let P := span B (U : Set M)
  have fg : U.FG := Module.Finite.iff_fg.mp inferInstance
  let : Module.Finite B P := Module.Finite.iff_fg.mpr fg.span
  refine ⟨P,subset_span ⟨Coalgebra.counit,δ.coeff_counit x⟩,Module.Finite.trans B P,?_⟩
  intro a y hy
  suffices ∀ b, δ.coeff b y ∈ P from this a
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,rfl⟩ := hy
    intro b
    exact subset_span ⟨(toConv c * toConv b).ofConv,(δ.coeff_mul c b x).symm⟩
  | zero => intro b; rw [map_zero]; exact P.zero_mem
  | add y z _ _ hy hz => intro b; rw [map_add]; exact P.add_mem (hy b) (hz b)
  | smul b y _ hy => exact stable_smul f δ h P y hy b


theorem restrict (h : Compatible f δ) (P : Submodule B M) (s : Stable δ P) :
    ∃ γ : LeftCoaction k H P, Compatible f γ := by
  let i := P.subtype.restrictScalars k
  have inj : Function.Injective i := Subtype.val_injective
  obtain ⟨γ,eq⟩ := δ.restrict i inj (fun a y => ⟨⟨_,s a y y.property⟩,rfl⟩)
  refine ⟨γ,fun b y => ?_⟩
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := H) i inj
  rw [eq, naturality f P.subtype, eq]
  exact h b (i y)

theorem descend (h : Compatible f δ) (P : Submodule B M) (s : Stable δ P) :
    ∃ γ : LeftCoaction k H (M ⧸ P), Compatible f γ ∧
      ∀ a x, γ.coeff a (P.mkQ x) = P.mkQ (δ.coeff a x) := by
  let p := P.mkQ.restrictScalars k
  obtain ⟨γ,eq⟩ := δ.descend p P.mkQ_surjective (fun a x hx =>
    (Submodule.Quotient.mk_eq_zero P).mpr (s a x ((Submodule.Quotient.mk_eq_zero P).mp hx)))
  refine ⟨γ,?_,?_⟩
  · intro b y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    rw [← map_smul]
    change γ.coact (p (b • x)) = action f _ (γ.coact (p x))
    rw [eq,eq,h,naturality f P.mkQ]
  · intro a x
    change CatLib.contractLeft _ a (γ.coact (p x)) = _
    rw [eq,contractLeft_lTensor]
    rfl

/-- Nichols–Zoeller. For an arbitrary left H-comodule with a compatible
left B-action, the underlying B-module is free. Only H has to be finite. -/
theorem free [FiniteDimensional k H] (hf : Function.Injective f) (h : Compatible f δ) :
    Module.Free B M := by
  let : FiniteDimensional k B := FiniteDimensional.of_injective f.toLinearMap hf
  apply free_of_stable_quotients (Stable δ)
  · intro a x hx
    rw [show x = 0 from hx,map_zero]
    exact zero_mem _
  · intro ι _ p dir st a x hx
    obtain ⟨i,hi⟩ := (mem_iSup_of_directed p dir).mp hx
    exact (mem_iSup_of_directed p dir).mpr ⟨i,st i a x hi⟩
  · intro P s ne
    obtain ⟨γ,hγ,eq⟩ := descend f δ h P s
    obtain ⟨x,hx⟩ : ∃ x, P.mkQ x ≠ 0 := by
      by_contra! e
      exact ne (top_unique fun x _ => (Submodule.Quotient.mk_eq_zero P).mp (e x))
    obtain ⟨N,mem,fin,st⟩ := exists_finite_stable f γ hγ (P.mkQ x)
    obtain ⟨τ,t⟩ := restrict f γ hγ N st
    refine ⟨N,fun e => hx (show P.mkQ x ∈ (⊥ : Submodule B (M ⧸ P)) from e ▸ mem),free_finite f τ hf t,?_⟩
    intro a y hy
    change P.mkQ (δ.coeff a y) ∈ N
    rw [← eq]
    exact st _ _ hy

end CatLib.RelativeHopfModule
