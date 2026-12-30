/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:44:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteExtension

/-! # Extending an action through profinite completion

Adapted from the finite-homomorphism and evaluation arguments in
constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451
(AnabelianGeometry/CoveringTowers/Profinite/FinitelyGenerated.lean and
AnabelianGeometry/TeichmullerForms/LGroup/Profinite.lean, Apache 2.0,
see LICENSES/gln). We extend the permutation action on maps to each
finite quotient and recover the original group by closed embedding.
This avoids putting a topology on the automorphism group itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Topology Function Set

variable {Γ P G Q : Type} [Group Γ] [Group P] [TopologicalSpace P] [Group G]
  [Group Q] [TopologicalSpace Q]

theorem finite_continuous_hom [Group.FG Γ] (s : Γ →* P) (d : DenseRange s)
    (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [T2Space Q] :
    Finite (P →ₜ* Q) := by
  obtain ⟨_,S,_,hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG Γ)
  refine Finite.of_injective (fun f : P →ₜ* Q => fun x : S => f (s x)) ?_
  intro f g h
  have e : f.toMonoidHom.comp s = g.toMonoidHom.comp s :=
    MonoidHom.eq_of_eqOn_dense hS (fun x hx => congrFun h ⟨x,hx⟩)
  exact DFunLike.coe_injective (d.equalizer f.continuous g.continuous
    (congrArg DFunLike.coe e))

variable (α : G →* MulAut P) (c : ∀ g, Continuous (α g))

private def permute (Q : Type) [Group Q] [TopologicalSpace Q] (c : ∀ g, Continuous (α g)) :
    G →* Equiv.Perm (P →ₜ* Q) :=
  MonoidHom.mk' (fun g => {
    toFun f := f.comp ⟨(α g⁻¹).toMonoidHom,c _⟩
    invFun f := f.comp ⟨(α g).toMonoidHom,c _⟩
    left_inv f := DFunLike.ext _ _ fun x => by
      change f (α g⁻¹ (α g x)) = f x
      rw [map_inv,MulAut.inv_apply_self]
    right_inv f := DFunLike.ext _ _ fun x => by
      change f (α g (α g⁻¹ x)) = f x
      rw [map_inv,MulAut.apply_inv_self] }) (fun g k => by
    ext f x
    change f (α (g*k)⁻¹ x) = f (α k⁻¹ (α g⁻¹ x))
    rw [mul_inv_rev,map_mul]
    rfl)

include c in
private theorem extend_finite_action [Group.FG Γ] (s : Γ →* P) (d : DenseRange s)
    [Finite Q] [T2Space Q] (q : P →ₜ* Q) :
    ∃ f : completion G × P → Q, Continuous f ∧ ∀ g x, f (incl G g,x) = q (α g x) := by
  have := finite_continuous_hom s d Q
  let := (⊥ : TopologicalSpace (Equiv.Perm (P →ₜ* Q)))
  have : DiscreteTopology (Equiv.Perm (P →ₜ* Q)) := ⟨rfl⟩
  obtain ⟨t,ht⟩ := extend_compact (permute α Q c)
  let e (x : Equiv.Perm (P →ₜ* Q) × P) := x.1 q x.2
  have he : Continuous e := continuous_prod_of_discrete_left.mpr fun a => (a q).continuous
  refine ⟨fun x => e (t x.1⁻¹,x.2),
    he.comp ((t.continuous.comp continuous_fst.inv).prodMk continuous_snd),fun g x => ?_⟩
  change t (incl G g)⁻¹ q x = _
  rw [← map_inv,ht]
  change q (α g⁻¹⁻¹ x) = _
  rw [inv_inv]

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]

private def quotient (N : OpenNormalSubgroup P) : P →ₜ* P ⧸ N.toSubgroup :=
  ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩

private theorem quotient_embedding : IsClosedEmbedding
    (fun x : P => fun N : OpenNormalSubgroup P => quotient N x) := by
  refine (continuous_pi fun N => (quotient N).continuous).isClosedEmbedding ?_
  intro x y h
  by_contra ne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton.isOpen_compl.preimage (continuous_const (y := x) |>.mul continuous_id))
    (show x * 1 ≠ y by simpa using ne)
  have hn : x⁻¹ * y ∈ N := QuotientGroup.eq.mp (congrFun h N)
  exact (show x * (x⁻¹ * y) ≠ y from hN hn) (mul_inv_cancel_left x y)

include c in
theorem extend_action [Group.FG Γ] (s : Γ →* P) (d : DenseRange s) :
    ∃ A : completion G →* MulAut P, (Continuous fun t : completion G × P => A t.1 t.2) ∧
      ∀ g, A (incl G g) = α g := by
  let D (x : P) (N : OpenNormalSubgroup P) := quotient N x
  have emb : IsClosedEmbedding D := quotient_embedding
  choose F cF hF using fun N : OpenNormalSubgroup P => extend_finite_action α c s d (quotient N)
  let w (t : completion G × P) (N : OpenNormalSubgroup P) := F N t
  have cw : Continuous w := continuous_pi cF
  have h (t : completion G × P) : w t ∈ range D := by
    apply closure_minimal _ (emb.isClosed_range.preimage cw)
      (((incl_dense G).prodMap (denseRange_id (X := P))) t)
    rintro _ ⟨⟨g,x⟩,rfl⟩
    exact ⟨α g x,funext fun N => (hF N g x).symm⟩
  choose f hf using h
  have cf : Continuous f := emb.isEmbedding.continuous_iff.mpr
    (show Continuous (D ∘ f) by rw [show D ∘ f = w from funext hf]; exact cw)
  have ev (g : G) (x : P) : f (incl G g,x) = α g x := emb.injective
    ((hf _).trans (funext fun N => hF N g x))
  have mul (a : completion G) (x y : P) : f (a,x*y) = f (a,x) * f (a,y) := by
    refine congrFun ((incl_dense G).equalizer
      (cf.comp (continuous_id.prodMk (continuous_const (y := x*y))))
      ((cf.comp (continuous_id.prodMk (continuous_const (y := x)))).mul
        (cf.comp (continuous_id.prodMk (continuous_const (y := y))))) ?_) a
    exact funext fun g => by simp [ev]
  have comp (a b : completion G) (x : P) : f (a*b,x) = f (a,f (b,x)) := by
    have e : (fun z : completion G × completion G => f (z.1*z.2,x)) =
        (fun z => f (z.1,f (z.2,x))) := by
      refine ((incl_dense G).prodMap (incl_dense G)).equalizer (by fun_prop) (by fun_prop) ?_
      refine funext fun z => ?_
      change f (incl G z.1 * incl G z.2,x) = f (incl G z.1, f (incl G z.2,x))
      rw [← map_mul,ev,ev,ev,map_mul,MulAut.mul_apply]
    exact congrFun e (a,b)
  have one (x : P) : f (1,x) = x := by simpa using ev 1 x
  let A (a : completion G) : MulAut P := {
    toFun x := f (a,x)
    invFun x := f (a⁻¹,x)
    left_inv x := by change f (a⁻¹,f (a,x)) = x; rw [← comp,inv_mul_cancel,one]
    right_inv x := by change f (a,f (a⁻¹,x)) = x; rw [← comp,mul_inv_cancel,one]
    map_mul' := mul a }
  exact ⟨MonoidHom.mk' A (fun a b => DFunLike.ext _ _ (comp a b)),cf,
    fun g => DFunLike.ext _ _ (ev g)⟩

end CatLib.Frobenius.External.Companion
