/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:33:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskAssembly

/-! # Testing and assembling covectors on invariant tensors of ind-objects -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)


variable {I : Type} {A : I → C} {X : Ind C}
    {x : ∀ i, Ind.yoneda.obj (A i) ⟶ X} {S : C} [Simple S]

omit [BraidedCategory C] in
/-- Any covector on the multiplicity space of a simple in an
ind-object is represented by a morphism to that simple. -/
theorem represent (ξ : Module.Dual ℂ ((J).obj S ⟶ X)) :
    ∃ f : X ⟶ (J).obj S, ∀ v, v ≫ f = (J).map (ξ v • 𝟙 S) := by
  let col (D : C) (z : (J).obj D ⟶ X) : (S ⟶ D) →ₗ[ℂ] ((J).obj S ⟶ X) :=
    (Linear.rightComp ℂ _ z).comp ((J).mapLinearMap ℂ)
  let val (D : C) (z : (J).obj D ⟶ X) : D ⟶ S :=
    (simplePairingEquiv ℂ S D).symm (ξ.comp (col D z))
  have hv (D : C) (z : (J).obj D ⟶ X) (u : S ⟶ D) :
      simpleScalar ℂ S (u ≫ val D z) = ξ ((J).map u ≫ z) :=
    DFunLike.congr_fun ((simplePairingEquiv ℂ S D).apply_symm_apply (ξ.comp (col D z))) u
  let k (D : C) (z : (J).obj D ⟶ X) := (J).map (val D z)
  have hc (D E : C) (m : D ⟶ E) (z : (J).obj E ⟶ X) :
      (J).map m ≫ k E z = k D ((J).map m ≫ z) := by
    unfold k
    rw [← Functor.map_comp]
    apply congrArg (J).map
    apply (simplePairingEquiv ℂ S D).injective
    apply LinearMap.ext
    intro v
    change simpleScalar ℂ S (v ≫ m ≫ _) = simpleScalar ℂ S (v ≫ val D _)
    rw [← Category.assoc,hv,hv,Functor.map_comp,Category.assoc]
  refine ⟨IndTensor.desc k hc,fun v => ?_⟩
  rw [IndTensor.comp_desc]
  have h := hv S v (𝟙 S)
  rw [Category.id_comp,CategoryTheory.Functor.map_id,Category.id_comp] at h
  unfold k
  rw [← h,simpleScalar_smul_id]

omit [BraidedCategory C] in
theorem test (hj : Joint x) (ξ : Module.Dual ℂ ((J).obj S ⟶ X))
    (zero : ∀ i (v : S ⟶ A i), ξ ((J).map v ≫ x i) = 0) : ξ = 0 := by
  obtain ⟨f,hf⟩ := represent ξ
  have he : f = 0 := by
    apply hj
    intro i
    obtain ⟨g,hg⟩ := (J).map_surjective (x i ≫ f)
    have hz : g = 0 := by
      apply (simplePairingEquiv ℂ S (A i)).injective
      rw [map_zero]
      apply LinearMap.ext
      intro v
      have e : v ≫ g = 0 := by
        apply (J).map_injective
        rw [Functor.map_comp,hg,← Category.assoc,hf,zero,zero_smul]
      change simpleScalar ℂ S (v ≫ g) = 0
      rw [e,map_zero]
    rw [← hg,hz,Functor.map_zero,comp_zero]
  apply LinearMap.ext
  intro v
  have h := hf v
  rw [he,comp_zero,← (J).map_zero S S] at h
  exact (smul_eq_zero.mp ((J).map_injective h.symm)).resolve_right (id_nonzero S)

omit [BraidedCategory C] in
theorem Assembly.covector (ha : Assembly x)
    (u : ∀ i, Module.Dual ℂ (S ⟶ A i)) :
    ∃ ξ : Module.Dual ℂ ((J).obj S ⟶ X), ∀ i (v : S ⟶ A i), ξ ((J).map v ≫ x i) = u i v := by
  let d (i) := (simplePairingEquiv ℂ S (A i)).symm (u i)
  obtain ⟨g,hg⟩ := ha (fun i => (J).map (d i))
  let E := LinearEquiv.ofBijective ((J).mapLinearMap ℂ (X := S) (Y := S))
    ⟨(J).map_injective,(J).map_surjective⟩
  refine ⟨(simpleScalar ℂ S).toLinearMap.comp
    (E.symm.toLinearMap.comp (Linear.rightComp ℂ _ g)),?_⟩
  intro i v
  change simpleScalar ℂ S (E.symm (((J).map v ≫ x i) ≫ g)) = _
  rw [Category.assoc,hg,← Functor.map_comp]
  change simpleScalar ℂ S (E.symm (E (v ≫ d i))) = _
  rw [E.symm_apply_apply]
  exact DFunLike.congr_fun ((simplePairingEquiv ℂ S (A i)).apply_symm_apply (u i)) v

omit [BraidedCategory C] in
theorem points_span (hj : Joint x) (L : Submodule ℂ ((J).obj S ⟶ X))
    (h : ∀ i (v : S ⟶ A i), (J).map v ≫ x i ∈ L) : L = ⊤ := by
  by_contra ne
  obtain ⟨ξ,hξ,hL⟩ := L.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr ne)
    inferInstance
  apply hξ
  apply test hj
  intro i v
  have he : ξ ((J).map v ≫ x i) ∈ L.map ξ := ⟨_,h i v,rfl⟩
  rw [hL] at he
  exact (Submodule.mem_bot ℂ).mp he

omit [BraidedCategory C] in
theorem points_induction (hj : Joint x) (P : ((J).obj S ⟶ X) → Prop)
    (single : ∀ i (v : S ⟶ A i), P ((J).map v ≫ x i))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (t : ℂ) a, P a → P (t • a))
    (z : (J).obj S ⟶ X) : P z := by
  let L : Submodule ℂ ((J).obj S ⟶ X) := {
    carrier := {a | P a}
    zero_mem' := zero
    add_mem' := fun {a b} => add a b
    smul_mem' := smul }
  change z ∈ L
  rw [points_span hj L single]
  exact Submodule.mem_top

end CatLib.Frobenius.Disk
