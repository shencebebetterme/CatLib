/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:10:32 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Additive

/-! # Comparing source and target closures on simple strands

The target caps give the second formulas in Douglas–Reutter,
Proposition 2.2.9 and Definition 2.3.1. We give a test on the
identities of simple strands for agreement of all four evaluations.
The comparison of the two cuts of a sphere is distinct from reversing
its coorientation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Limits Bicategory Gray
set_option backward.isDefEq.respectTransparency false

section Inspection
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [Linear k C] [Linear k D]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- Pull back a cyclic trace through a linear functor. -/
def pullTrace (t : CyclicTrace k D V) (F : C ⥤ D) [F.Additive] [F.Linear k] : CyclicTrace k C V where
  tr f := (t.tr (F.obj f)).comp (F.mapLinearMap k)
  cyclic u v := by
    change t.tr _ (F.map (u ≫ v)) = t.tr _ (F.map (v ≫ u))
    rw [F.map_comp, F.map_comp, t.cyclic]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Traces agreeing on the identities of simple strands agree on every
coupon by cutting open a decomposition into simples. -/
theorem trace_ext [IsAlgClosed k] [LocallyFinite k C] (t s : CyclicTrace k C V)
    (e : ∀ (f : C) [Simple f], t.tr f (𝟙 f) = s.tr f (𝟙 f))
    {f : C} (hf : IsFiniteSemisimple f) (u : f ⟶ f) : t.tr f u = s.tr f u := by
  obtain ⟨n,V,hV,⟨a⟩⟩ := hf
  let p j := a.hom ≫ biproduct.π V j
  let i j := biproduct.ι V j ≫ a.inv
  have h : ∑ j, p j ≫ i j = 𝟙 f := by
    simp only [p,i,Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  rw [trace_resolution t p i h, trace_resolution s p i h]
  apply Finset.sum_congr rfl
  intro j _
  let := hV j
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k (i j ≫ u ≫ p j)
  rw [← hr, map_smul, map_smul, e]

end Inspection

namespace Surface

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y} (S : Surface G)

/-- Front evaluation by closing the strand at its target with `e_{Y#}`. -/
def frontCap (u : f ⟶ f) : 𝟙 G.unit ⟶ 𝟙 G.unit :=
  (S.planar.dual ((leftTensor G (S.dual Y)).map f ≫ (S.negative Y).ev)).right
    ((leftTensor G (S.dual Y)).map₂ u ▷ (S.negative Y).ev)

/-- Back evaluation by closing the strand at its target with `e_Y`. -/
def backCap (u : f ⟶ f) : 𝟙 G.unit ⟶ 𝟙 G.unit :=
  (S.planar.dual ((rightTensor G (S.dual Y)).map f ≫ (S.positive Y).ev)).right
    ((rightTensor G (S.dual Y)).map₂ u ▷ (S.positive Y).ev)

/-- All four ways of evaluating the sphere give the same result. -/
def FourClosures : Prop :=
  ∀ {X Y : B} {f : X ⟶ Y} (u : f ⟶ f),
    S.front u = S.back u ∧ S.front u = S.frontCap u ∧ S.front u = S.backCap u

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

/-- Right planar closure of a strand ending at the vacuum. -/
def vacuumRight (A : B) : CyclicTrace k (A ⟶ G.unit) k where
  tr h := (scalar k G.unit).toLinearMap.comp ((S.planar.rightTrace k A G.unit).tr h)
  cyclic u v := congrArg (scalar k G.unit) (S.planar.cyclic_right u v)

include lin in
/-- Over a splitting field the four evaluations agree on every coupon iff
they agree on the identities of the simple strands. -/
theorem fourClosures_iff :
    S.FourClosures ↔ ∀ {X Y : B} (f : X ⟶ Y) [Simple f],
      S.front (𝟙 f) = S.back (𝟙 f) ∧ S.front (𝟙 f) = S.frontCap (𝟙 f) ∧
        S.front (𝟙 f) = S.backCap (𝟙 f) := by
  refine ⟨fun h _ _ f _ => h (𝟙 f), ?_⟩
  intro h X Y f u
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := lin.left_add
  let := lin.left_linear
  let := lin.right_add
  let := lin.right_linear
  let b := pullTrace (S.planar.trace k G.unit (G.obj Y (S.dual X)))
    ((rightTensor G (S.dual X)).mapFunctor X Y ⋙ precomp _ (S.negative X).coev)
  let p := pullTrace (S.vacuumRight k (G.obj (S.dual Y) X))
    ((leftTensor G (S.dual Y)).mapFunctor X Y ⋙ postcomp _ (S.negative Y).ev)
  let q := pullTrace (S.vacuumRight k (G.obj X (S.dual Y)))
    ((rightTensor G (S.dual Y)).mapFunctor X Y ⋙ postcomp _ (S.positive Y).ev)
  have hf := LocallyFiniteSemisimple.semisimple (k := k) f
  exact ⟨(scalar k G.unit).injective (trace_ext (S.trace k lin X Y) b
      (fun g _ => congrArg (scalar k G.unit) (h g).1) hf u),
    (scalar k G.unit).injective (trace_ext (S.trace k lin X Y) p
      (fun g _ => congrArg (scalar k G.unit) (h g).2.1) hf u),
    (scalar k G.unit).injective (trace_ext (S.trace k lin X Y) q
      (fun g _ => congrArg (scalar k G.unit) (h g).2.2) hf u)⟩

omit [∀ X Y : B, Abelian (X ⟶ Y)] [SimpleObject G.unit] in
/-- Target closure permits evaluation of the right planar trace first. -/
theorem cap_iterated (u : f ⟶ f) :
    S.frontCap u = S.frontCap ((S.planar.dual f).right u) := by
  let F := leftTensor G (S.dual Y)
  let e := (S.negative Y).ev
  unfold frontCap
  rw [(S.compatible.comp (F.map f) e).right, (S.compatible.comp (F.map (𝟙 Y)) e).right,
    Ambi.comp_right, Ambi.comp_right, (S.left _ f).right, (S.left _ (𝟙 Y)).right,
    Ambi.map_right, Ambi.map_right, (S.compatible.identity Y).right]
  have norm (v : 𝟙 Y ⟶ 𝟙 Y) : (Ambi.identity Y).right v = v := by
    simp only [Ambi.right, Ambi.identity, Bicategory.Adjunction.id]
    rw [Bicategory.id_whiskerLeft, Bicategory.unitors_equal]
    simp
  rw [norm]

/-- When the source and target closures agree, the spherical value of
a strand ending at a simple object is the right planar scalar times the
sphere value at that target. -/
theorem evaluate_target (hs : S.FourClosures) [SimpleObject Y] (u : f ⟶ f) :
    (S.trace k lin X Y).tr f u =
      scalar k Y ((S.planar.dual f).right u) * S.dim k lin (𝟙 Y) := by
  let := LocallyFiniteSemisimple.finite (k := k) Y Y
  have e : (S.trace k lin X Y).tr f u =
      (S.trace k lin Y Y).tr (𝟙 Y) ((S.planar.dual f).right u) := by
    change scalar k G.unit (S.front u) = scalar k G.unit (S.front ((S.planar.dual f).right u))
    rw [(hs u).2.1, S.cap_iterated u, ← (hs _).2.1]
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k ((S.planar.dual f).right u)
  rw [e, ← hr, map_smul, map_smul, scalar_id, smul_eq_mul, smul_eq_mul, mul_one]
  rfl

/-- The right trace form of relative multiplicativity, DR Proposition B.1. -/
theorem dim_comp_right (hs : S.FourClosures) [SimpleObject Y]
    {Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.dim k lin (f ≫ g) = scalar k Y ((S.planar.dual f).right (𝟙 f)) * S.dim k lin g := by
  have hf : S.dim k lin f =
      scalar k Y ((S.planar.dual f).right (𝟙 f)) * S.dim k lin (𝟙 Y) :=
    S.evaluate_target k lin hs (𝟙 f)
  have nz : S.dim k lin (𝟙 Y) ≠ 0 := S.planar.sphere_ne_zero k lin (S.positive Y)
  rw [S.dim_comp k lin, hf, mul_right_comm, mul_div_cancel_right₀ _ nz]

end Surface
end CatLib.TwoCategory.StateSum
