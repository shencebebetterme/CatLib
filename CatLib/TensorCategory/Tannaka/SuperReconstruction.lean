/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:13 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.FiberDimension
public import CatLib.TensorCategory.Tannaka.SuperTrace
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Super-Tannakian reconstruction over the complex numbers

An exact faithful super fiber functor on a symmetric complex fusion
category yields an equivalence with `Rep(G,u)`. Indeed,
`|tr(z_S)| = |dim(S)| = FPdim(S) = dim F(S)` on every simple `S`.
The involution `z_S` is therefore scalar, so parity lifts to every object
by semisimplicity. This argument does not assume that the fiber functor
is full, that parity lifts, or that the category has a chosen positive pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- For a faithful additive functor from a semisimple source, a natural
endomorphism lifts objectwise if its components at simple representatives do. -/
theorem lifts_of_simple {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Faithful] [F.Additive] (a : F ⟶ F)
    (ss : ∀ X : C, IsFiniteSemisimple X)
    (lift : ∀ i : SimpleClass C, ∃ f : i.rep ⟶ i.rep, F.map f = a.app i.rep)
    (X : C) : ∃ p : X ⟶ X, F.map p = a.app X := by
  choose u hu using lift
  have natural (i j : SimpleClass C) (f : i.rep ⟶ j.rep) : f ≫ u j = u i ≫ f := by
    apply F.map_injective
    rw [F.map_comp, F.map_comp, hu, hu, a.naturality]
  obtain ⟨p,hp⟩ := Semisimple.exists_component_on_simples (𝟭 C) (𝟭 C) u natural X (ss X)
  refine ⟨p, Semisimple.map_ext_simple F (ss X) ?_⟩
  intro i f
  have hpᵢ : f ≫ p = u i ≫ f := hp i f
  rw [← F.map_comp, hpᵢ, F.map_comp, hu, a.naturality]

universe w u v

/-- An involution whose trace equals the dimension has zero odd projector. -/
theorem involution_eq_id_of_trace {k : Type w} [Field k] [CharZero k]
    {X : ModuleCat.{w} k} [FiniteDimensional k X] (p : X ⟶ X)
    (hp : p ≫ p = 𝟙 X) (ht : LinearMap.trace k X p.hom = Module.finrank k X) :
    p = 𝟙 X := by
  have idem : IsIdempotentElem (Parity.odd k p).hom :=
    congrArg ModuleCat.Hom.hom (Parity.odd_odd k p hp)
  have e : Parity.odd k p = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idem
    change LinearMap.trace k X ((2 : k)⁻¹ • (LinearMap.id - p.hom)) = 0
    rw [map_smul, map_sub, LinearMap.trace_id, ht, sub_self, smul_zero]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (inv_ne_zero two_ne_zero))).symm

namespace IsSuperFiberFunctor
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [SymmetricCategory C]
    {F : C ⥤ ModuleCat ℂ} [F.Monoidal] {z : TensorAut F} (h : IsSuperFiberFunctor F z)

include h in
/-- Each simple representation of the source category is purely even or purely odd. -/
theorem pure_simple (i : SimpleClass C) :
    z.asIso.hom.hom.app i.rep = 𝟙 _ ∨ z.asIso.hom.hom.app i.rep = -𝟙 _ := by
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let := h.finite i.rep
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  let p := (symmetricRibbon C).toBraidingTwist.toPivotal
  let d := pivotalDimension ℂ p i.rep
  let a : F.obj i.rep ⟶ F.obj i.rep := z.asIso.hom.hom.app i.rep
  have hs : p.IsSpherical := (symmetricRibbon C).isSpherical
  have real : (d.re : ℂ) = d := Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs _)
  have weak := IsIntegralFusion.isWeaklyIntegral ℂ (integral_of_fiberFunctor F h.toIsFiberFunctorBase)
  have norm := norm_pivotalDimension_eq_of_weaklyIntegral p hs weak i
  change ‖d‖ = _ at norm
  rw [← real, Complex.norm_real, Real.norm_eq_abs,
    fusionFPDim_eq_finrank_of_tensorFunctor F h.finite] at norm
  have sq : d ^ 2 = (Module.finrank ℂ (F.obj i.rep) : ℂ) ^ 2 := by
    rw [← real, ← Complex.ofReal_pow, ← sq_abs, norm]
    simp
  have tr : d = LinearMap.trace ℂ (F.obj i.rep) a.hom := h.pivotalDimension_eq_trace i.rep
  rw [tr] at sq
  have inv : a ≫ a = 𝟙 _ := h.square_app i.rep
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with pos | neg
  · exact .inl (involution_eq_id_of_trace a inv pos)
  · have neginv : (-a) ≫ (-a) = 𝟙 _ := by simp [inv]
    have eq : -a = 𝟙 _ := involution_eq_id_of_trace (-a) neginv (by
      change LinearMap.trace ℂ (F.obj i.rep) (-a.hom) = _
      rw [map_neg, neg, neg_neg])
    exact .inr ((neg_neg a).symm.trans (congrArg Neg.neg eq))

include h in
/-- Over `ℂ` the parity of a super fiber functor on a symmetric fusion category lifts. -/
theorem lifts : LiftsParity z := by
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let := h.faithful
  apply lifts_of_simple F z.asIso.hom.hom (IsMultifusionCategory.semisimple (k := ℂ))
  intro i
  rcases h.pure_simple i with pos | neg
  · exact ⟨𝟙 _, (F.map_id _).trans pos.symm⟩
  · exact ⟨-𝟙 _, F.map_neg.trans ((congrArg Neg.neg (F.map_id _)).trans neg.symm)⟩

include h in
/-- Given a super fiber functor, reconstruct `C ≃ᵇʳ Rep(G,u)` for the finite
group `G = Aut⊗(F)` with distinguished central involution `u = z`. -/
theorem reconstruct :
    ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ (e : G ≃* TensorAut F) (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        e u = z ∧
        letI : BraidedCategory (FDRep ℂ G) := (representationSymmetry ℂ u hu sq).toBraidedCategory
        ∃ E : LinearBraidedEquivalence ℂ C (FDRep ℂ G),
          E.equiv.functor ⋙ Action.forget (FGModuleCat ℂ) G ⋙ (ModuleCat.isFG ℂ).ι = F :=
  h.reconstruct_of_lift h.lifts (IsMultifusionCategory.semisimple (k := ℂ))

end IsSuperFiberFunctor
end CatLib.Tannaka
