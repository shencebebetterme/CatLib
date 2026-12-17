/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:35:37 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PositiveSymmetry

/-! # Parity is intrinsic to a symmetric fusion category

For two super fiber functors the traces of parity agree, since they
compute the same symmetric dimension. Their ordinary dimensions agree
as well, since they both give the Frobenius–Perron dimension. Thus if a
source involution gives parity for one functor it gives parity for every
other functor. This avoids any embedding of the ground field into ℂ.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]

/-- On a simple object a tensor involution acts by one of the two signs. -/
theorem Parity.simple_sign (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] (p : Parity C) (X : C) [Simple X] :
    p.app X = 𝟙 _ ∨ p.app X = -𝟙 _ := by
  obtain ⟨a,ha⟩ := (split_of_isAlgClosed C k X).2 (End.of (p.app X))
  have sq : a ^ 2 = (1 : k) ^ 2 := by
    apply (split_of_isAlgClosed C k X).1
    rw [pow_two, map_mul, ha, one_pow, map_one]
    exact End.ext (p.square X)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with h | h
  · left
    rw [h, map_one] at ha
    exact congrArg End.asHom ha.symm
  · right
    rw [h, map_neg, map_one] at ha
    exact congrArg End.asHom ha.symm

namespace Tannaka.IsSuperFiberFunctor
variable {F G : C ⥤ ModuleCat.{w} k} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G}

/-- The same lift of parity works on all super fiber functors. -/
theorem same_parity (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t)
    (p : Parity C) (hp : ∀ X, F.map (p.app X) = z.asIso.hom.hom.app X)
    (X : C) : G.map (p.app X) = t.asIso.hom.hom.app X := by
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  have simple (i : SimpleClass C) : G.map (p.app i.rep) = t.asIso.hom.hom.app i.rep := by
    let Y := i.rep
    let := hF.finite Y
    let := hG.finite Y
    have dim := (fusionFPDim_eq_finrank_of_tensorFunctor F hF.finite Y).symm.trans
      (fusionFPDim_eq_finrank_of_tensorFunctor G hG.finite Y)
    have rank : Module.finrank k (F.obj Y) = Module.finrank k (G.obj Y) := by exact_mod_cast dim
    let a : G.obj Y ⟶ G.obj Y := t.asIso.hom.hom.app Y
    have inv : a ≫ a = 𝟙 _ := hG.square_app Y
    have tr : LinearMap.trace k (G.obj Y) a.hom =
        LinearMap.trace k (F.obj Y) (F.map (p.app Y)).hom := by
      rw [hp]
      exact (hG.pivotalDimension_eq_trace Y).symm.trans (hF.pivotalDimension_eq_trace Y)
    change G.map (p.app Y) = a
    rcases p.simple_sign k Y with pos | neg
    · rw [pos, G.map_id]
      apply (involution_eq_id_of_trace a inv ?_).symm
      rw [tr, pos, F.map_id, ← rank]
      exact LinearMap.trace_id k (F.obj Y)
    · rw [neg, G.map_neg, G.map_id]
      have eq : -a = 𝟙 _ := involution_eq_id_of_trace (-a) (by simp [inv]) (by
        change LinearMap.trace k (G.obj Y) (-a.hom) = _
        rw [map_neg, tr, neg, F.map_neg, F.map_id, ← rank]
        change -LinearMap.trace k (F.obj Y) (-LinearMap.id) = _
        rw [map_neg, neg_neg, LinearMap.trace_id])
      rw [← eq, neg_neg]
  apply Semisimple.map_ext_simple G (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  rw [← G.map_comp, p.natural, G.map_comp, simple]
  exact (t.asIso.hom.hom.naturality f).symm

/-- If the Koszul correction by `p` is Tannakian, every super fiber functor
carries `p` to its parity automorphism. -/
theorem parity_of_koszul (h : IsSuperFiberFunctor F z) (p : Parity C)
    (hp : letI := p.koszul k; IsTannakian k C) (X : C) :
    F.map (p.app X) = z.asIso.hom.hom.app X := by
  obtain ⟨G,m,t,hG,lift⟩ := p.exists_superFiberFunctor_of_koszul k hp
  exact hG.same_parity h p lift X

end Tannaka.IsSuperFiberFunctor
end CatLib
