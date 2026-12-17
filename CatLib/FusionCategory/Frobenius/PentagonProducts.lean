/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:53:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InverseShift
public import CatLib.FusionCategory.Frobenius.PentagonExpansion
public import CatLib.FusionCategory.Frobenius.HexagonRelations

/-! # The two traces around a pentagon of rank-one perturbations

The braid relation compares a product of three factors with its
reverse. Each factor is a scalar plus a linear combination of the
five deviations. Inserting a letter at either end and discarding
terms of degree at most four isolates the two oriented cycles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.PentagonWalk
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

theorem kill {X Y Z : M} (hx : RankOneOrZero X) (hz : RankOneOrZero Z)
    (bad : ¬ Commute X Y) (a : Commute X Z) (b : Commute Y Z) : X*Z = 0 := by
  by_contra ne
  have u := (rank_one_commuting hx hz a).resolve_left ne
  have v := (rank_one_commuting hz hx a.symm).resolve_left (by rwa [← a.eq])
  have nz : tr Z ≠ 0 := fun e => ne (u.trans (by rw [e,zero_smul]))
  have eq : X = (tr Z)⁻¹ • tr X • Z := by
    rw [← v,← a.eq,u,inv_smul_smul₀ nz]
  exact bad (eq.symm ▸ (b.symm.smul_left _).smul_left _)

variable {a b c d e : (End ℂ V)ˣ}
    (A : ReflectionData a) (B : ReflectionData b) (C : ReflectionData c)
    (D : ReflectionData d) (E : ReflectionData e)
    (p : Hexagon.Five a b c d e)

include p in
theorem scaled (ad : A.X * D.X = 0) (ec : E.X * C.X = 0) :
    ∃ u v : ℂ, IsIntegral ℤ u ∧ IsIntegral ℤ v ∧
      let X := (D.X + u • A.X) + D.c • 1
      let Y := (C.X + v • E.X) + C.c • 1
      X * Y * b.val = b.val * Y * X := by
  obtain ⟨u,iu,hu⟩ := A.product D ad
  obtain ⟨v,iv,hv⟩ := E.product C ec
  have rel : (a⁻¹*d)*(e⁻¹*c)*b = b*(e⁻¹*c)*(a⁻¹*d) := by
    calc
      _ = ((a⁻¹*d*b⁻¹)*(b*e⁻¹*c))*b := by group
      _ = _ := by rw [p.rel.eq]; group
  refine ⟨u,v,iu,iv,?_⟩
  dsimp only
  rw [← hu,← hv]
  simp only [smul_mul_assoc,mul_smul_comm]
  rw [smul_comm E.c A.c]
  exact congrArg (fun x => A.c • E.c • x.val) rel

include p in
theorem both {S : Set (End ℂ V)} (test : Tests S 4)
    (ha : A.X ∈ S) (hb : B.X ∈ S) (hc : C.X ∈ S) (hd : D.X ∈ S) (he : E.X ∈ S)
    (ad : Commute A.X D.X) (ce : Commute C.X E.X)
    (ab : ¬ Commute A.X B.X) (bc : ¬ Commute B.X C.X) (cd : ¬ Commute C.X D.X) :
    IsIntegral ℤ (tr (A.X * B.X * C.X * D.X * E.X)) ∧
    IsIntegral ℤ (tr (E.X * D.X * C.X * B.X * A.X)) := by
  have da := kill A.rank D.rank ab ad (B.commute D p.db.symm)
  have ac := kill C.rank A.rank cd (C.commute A p.ac.symm) ad.symm
  have ca := (A.commute C p.ac).eq.trans ac
  have be := kill B.rank E.rank bc (B.commute E p.be) ce
  have eb := (E.commute B p.be.symm).eq.trans be
  have ec := ce.symm.eq.trans (kill C.rank E.rank (fun h => bc h.symm) ce (B.commute E p.be))
  obtain ⟨u,v,iu,iv,rel⟩ := scaled A C D E p da ec
  let X := D.X + u • A.X
  let Y := C.X + v • E.X
  have x : Combination S X := .add (.mem hd) (.smul iu (.mem ha))
  have y : Combination S Y := .add (.mem hc) (.smul iv (.mem he))
  have z : Combination S B.X := .mem hb
  have left : X * Y * B.X = D.X * C.X * B.X := by
    unfold X Y
    rw [mul_assoc,add_mul C.X,smul_mul_assoc,eb,smul_zero,add_zero,
      ← mul_assoc,add_mul _ _ C.X,smul_mul_assoc,ca,smul_zero,add_zero]
  have right : B.X * Y * X = B.X * C.X * D.X := by
    unfold X Y
    rw [mul_add B.X,mul_smul_comm,be,smul_zero,add_zero,mul_add,mul_smul_comm,
      mul_assoc B.X C.X A.X,ac,mul_zero,smul_zero,add_zero]
  have diff (L R : M) (l : L ∈ S) (r : R ∈ S) :
      IsIntegral ℤ (tr (L * (B.X * C.X * D.X) * R) - tr (L * (D.X * C.X * B.X) * R)) := by
    have f := test.truncate l r x y z D.integral C.integral B.integral
    have g := test.truncate l r z y x B.integral C.integral D.integral
    change (X + D.c • 1) * (Y + C.c • 1) * b.val =
      b.val * (Y + C.c • 1) * (X + D.c • 1) at rel
    rw [B.eq] at rel
    rw [← right,← left]
    have t := f.sub g
    have group3 (a b c : M) : L*a*b*c*R = L*(a*b*c)*R := by simp only [mul_assoc]
    simp only [group3,rel] at t
    convert t using 1
    abel
  constructor
  · have t := diff _ _ ha he
    rw [mul_assoc A.X (D.X * C.X * B.X),mul_assoc _ B.X E.X,be,mul_zero,mul_zero,
      map_zero,sub_zero] at t
    simpa only [mul_assoc] using t
  have t := diff _ _ he ha
  rw [← mul_assoc E.X,← mul_assoc E.X,eb,zero_mul,zero_mul,zero_mul,map_zero,zero_sub] at t
  simpa only [mul_assoc,neg_neg] using t.neg

end CatLib.Frobenius.RankOneUpdate.PentagonWalk
