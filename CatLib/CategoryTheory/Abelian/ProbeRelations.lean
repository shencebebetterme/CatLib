/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:29:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeComposition
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Imposing finitely many relations on a projective probe

Quotient the probe Hom(P,−) ⊗ P so that its universal element commutes
with the specified endomorphisms of P. The presentation is pointwise,
and the representing property survives right exact linear postcomposition.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable (k : Type*) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : M) [Projective P] (S : RightExactLinearFunctor k M N)

local notation "V" => probe k P P
local notation "u" => column k P P

theorem post_bijective (G : RightExactLinearFunctor k M N) :
    Function.Bijective (fun a : (V).obj ⋙ S.obj ⟶ G.obj => S.obj.map u ≫ a.app P) := by
  let : S.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ S.property.1
  let : S.obj.Linear k := S.property.2
  let i := postIso k P P S.obj
  have h : S.obj.map u ≫ i.hom.app P = column k P (S.obj.obj P) := postIso_column k P P S.obj
  constructor
  · intro a b e
    let x : probe k P (S.obj.obj P) ⟶ G := ObjectProperty.homMk (i.inv ≫ a)
    let y : probe k P (S.obj.obj P) ⟶ G := ObjectProperty.homMk (i.inv ≫ b)
    have w : x = y := by
      apply probe_ext
      change _ ≫ i.inv.app P ≫ a.app P = _ ≫ i.inv.app P ≫ b.app P
      rw [← h, assoc, assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
      exact e
    exact (cancel_epi i.inv).mp (congrArg (fun t => t.hom) w)
  · intro f
    refine ⟨i.hom ≫ (extend (F := G) f).hom, ?_⟩
    change S.obj.map u ≫ i.hom.app P ≫ _ = f
    rw [← assoc, h, column_extend]

/-- The relation expressing equivariance of the universal element. -/
def rel (r : P ⟶ P) : (V) ⟶ (V) :=
  extend (r ≫ u - u ≫ (V).obj.map r)

variable {n : ℕ} (r : Fin n → (P ⟶ P))
def relations : (⨁ fun _ : Fin n => V) ⟶ (V) :=
  biproduct.desc fun i => rel k P (r i)

/-- The probe with equivariance relations. -/
def quotient : RightExactLinearFunctor k M M := cokernel (relations k P r)

def projection : (V) ⟶ quotient k P r := cokernel.π (relations k P r)

theorem rel_projection (i : Fin n) : rel k P (r i) ≫ projection k P r = 0 := by
  have h := cokernel.condition (relations k P r)
  rw [← show biproduct.ι (fun _ : Fin n => V) i ≫ relations k P r = rel k P (r i) from
    biproduct.ι_desc _ _, assoc]
  exact (congrArg (biproduct.ι _ i ≫ ·) h).trans comp_zero

def element : P ⟶ (quotient k P r).obj.obj P := u ≫ (projection k P r).hom.app P

theorem element_comm (i : Fin n) :
    r i ≫ element k P r = element k P r ≫ (quotient k P r).obj.map (r i) := by
  have h := congrArg (fun t : (V) ⟶ quotient k P r => t.hom.app P) (rel_projection k P r i)
  change (rel k P (r i)).hom.app P ≫ (projection k P r).hom.app P = 0 at h
  have w := congrArg (u ≫ ·) h
  rw [← assoc, rel, column_extend, Preadditive.sub_comp, assoc, assoc,
    (projection k P r).hom.naturality, comp_zero, sub_eq_zero] at w
  rw [element, assoc]
  exact w

set_option quotPrecheck false in
local notation "J" => (rightExactLinear k M M).ι ⋙ (Functor.whiskeringRight M M N).obj S.obj

theorem post_rel_iff (G : RightExactLinearFunctor k M N) (a : (V).obj ⋙ S.obj ⟶ G.obj)
    (g : P ⟶ P) :
    (J).map (rel k P g) ≫ a = 0 ↔
      S.obj.map g ≫ S.obj.map u ≫ a.app P = (S.obj.map u ≫ a.app P) ≫ G.obj.map g := by
  let : S.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ S.property.1
  rw [← (post_bijective k P S G).injective.eq_iff]
  change S.obj.map u ≫ S.obj.map ((rel k P g).hom.app P) ≫ a.app P = S.obj.map u ≫ 0 ↔ _
  rw [← S.obj.map_comp_assoc, rel, column_extend, S.obj.map_sub, Preadditive.sub_comp,
    S.obj.map_comp, S.obj.map_comp, assoc, assoc, comp_zero, sub_eq_zero]
  have h : S.obj.map ((V).obj.map g) ≫ a.app P = a.app P ≫ G.obj.map g := a.naturality g
  rw [h, assoc]

theorem post_descent (G : RightExactLinearFunctor k M N)
    (f : S.obj.obj P ⟶ G.obj.obj P) (h : ∀ i, S.obj.map (r i) ≫ f = f ≫ G.obj.map (r i)) :
    ∃! a : (quotient k P r).obj ⋙ S.obj ⟶ G.obj, S.obj.map (element k P r) ≫ a.app P = f := by
  let : S.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ S.property.1
  let : PreservesFiniteColimits S.obj := S.property.1
  let : (J).Additive := by
    constructor
    intro X Y x y
    ext m
    exact S.obj.map_add
  obtain ⟨a, ha⟩ := (post_bijective k P S G).surjective f
  change S.obj.map u ≫ a.app P = f at ha
  have eq : (J).map (relations k P r) ≫ a = 0 := by
    let W := fun _ : Fin n => V
    apply (cancel_epi ((J).mapBiproduct W).inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [← assoc, Functor.mapBiproduct_inv, biproduct.ι_desc, ← (J).map_comp_assoc,
      relations, biproduct.ι_desc, comp_zero, comp_zero, post_rel_iff, ha]
    exact h i
  have hc := isColimitCoforkMapOfIsColimit' (J) (cokernel.condition (relations k P r))
    (cokernelIsCokernel _)
  obtain ⟨b, hb⟩ := CokernelCofork.IsColimit.desc' hc a eq
  have hb' : (J).map (projection k P r) ≫ b = a := hb
  refine ⟨b, ?_, ?_⟩
  · dsimp only
    rw [← ha, ← hb', element, S.obj.map_comp, assoc]
    rfl
  intro c h'
  apply Cofork.IsColimit.hom_ext hc
  change (J).map (projection k P r) ≫ c = (J).map (projection k P r) ≫ b
  rw [hb']
  apply (post_bijective k P S G).injective
  rw [element, S.obj.map_comp, assoc] at h'
  exact h'.trans ha.symm

end CatLib.ProjectiveEvaluation
