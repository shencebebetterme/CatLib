/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X6.Edge4
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X6.Layout

/-! # From the vertical connection to the X6 algebra coordinates

Start with tensoring on the regular component. Move the cap and
the two trivalent vertices along 0 → 21 → 2 → 22 → 1 using their
commutation with the vertical translation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Flat.X6
open CategoryTheory MonoidalCategory CatLib.Connection
open Horizontal (edge)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

variable {A C : Type*} [Category* A] [FusionCategory ℂ A]
    [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Label → C} {X G : C ⥤ C} [X.Additive] [X.Linear ℂ] [G.Additive] [G.Linear ℂ]
    {χ : G ⋙ X ≅ X ⋙ G} {U : A}
    {g : Vertical V G edge} {h : Connection.Horizontal V X N.d}
    {c : Crossing ℂ h g χ} (disp : Horizontal.Displays c N.D N.E)
    (s : Connection.Basis ℂ V) (r : Connection.Regular ℂ χ (V 0) U)

include disp in
private theorem cap (p : X ⋙ X ⟶ 𝟭 C) (flat : FlatCap χ p)
    (start : h.cap s p 0 = N.cap 0 (K 0) capDen) :
    h.cap s p 1 = N.cap 1 (K 1) capDen := by
  have Q (x v : Label) (e : edge x v) := Network.slide_cap support disp s e p flat
  rw [Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,capStep1,capStep2,capStep3,capStep4]

include disp in
private theorem vertex0 (m : X ⋙ X ⟶ X) (flat : FlatTri χ m)
    (start : h.tri s m 0 = N.vertex 0 (T0 0) den) :
    h.tri s m 1 =
      stepTri N.direct N.inverse 22 1 (N.vertex 22 (T0 22) den) := by
  have Q (x v : Label) (e : edge x v) := Network.slide_tri support disp s e m flat
  rw [Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,tri0Step1,tri0Step2,tri0Step3]

include disp in
private theorem vertex1 (m : X ⋙ X ⟶ X) (flat : FlatTri χ m)
    (start : h.tri s m 0 = N.vertex 0 (T1 0) den) :
    h.tri s m 1 =
      stepTri N.direct N.inverse 22 1 (N.vertex 22 (T1 22) den) := by
  have Q (x v : Label) (e : edge x v) := Network.slide_tri support disp s e m flat
  rw [Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,tri1Step1,tri1Step2,tri1Step3]

include disp s r in
theorem cells : Nonempty (AlgebraX6.Cells U) := by
  let F : PathFrame U AlgebraX6.slot := layout.frame s h r
  have e0 := vertex0 disp s _ (r.flat_mul (F.tri AlgebraX6.b))
    (layout.root_vector s h r AlgebraX6.b root0)
  have e1 := vertex1 disp s _ (r.flat_mul (F.tri AlgebraX6.a))
    (layout.root_vector s h r AlgebraX6.a root1)
  refine ⟨⟨F.cap 1,F.tri,F.toUnit,F.out,F.unit_row,?_,?_,F.cap_row,?_,
    AlgebraX6.path_block F,?_,?_,?_,?_⟩⟩
  · intro j
    erw [Layout.right_scalar,e0,unit0]
    exact scalar0 j
  · intro j
    erw [Layout.right_scalar,e1,unit1]
    exact scalar1 j
  · intro j
    have e := cap disp s _ (r.flat_ev (F.cap 1)) (layout.root_cap s h r cap_root)
    erw [Layout.right_cap,e]
    exact cap_entry j
  · intro j
    erw [Layout.right_pair,e0]
    have hq := contract00 (index j).1 (index j).2.1 (index j).2.2
    refine Eq.trans ?_ (hq.trans (Eq.trans ?_ (AlgebraX6.Columns.contractions j).1))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· * _) (root0 k).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg₂ (· * ·) (root0 k) (entry0 j k)
  · intro j
    erw [Layout.right_pair,e1]
    have hq := contract11 (index j).1 (index j).2.1 (index j).2.2
    refine Eq.trans ?_ (hq.trans (Eq.trans ?_ (AlgebraX6.Columns.contractions j).2.1))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· * _) (root1 k).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg₂ (· * ·) (root1 k) (entry1 j k)
  · intro j
    erw [Layout.right_pair,e0]
    have hq := contract01 (index j).1 (index j).2.1 (index j).2.2
    refine Eq.trans ?_ (hq.trans (Eq.trans ?_ (AlgebraX6.Columns.contractions j).2.2.1))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· * _) (root1 k).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg₂ (· * ·) (root1 k) (entry0 j k)
  · intro j
    erw [Layout.right_pair,e1]
    have hq := contract10 (index j).1 (index j).2.1 (index j).2.2
    refine Eq.trans ?_ (hq.trans (Eq.trans ?_ (AlgebraX6.Columns.contractions j).2.2.2))
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· * _) (root0 k).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg₂ (· * ·) (root0 k) (entry1 j k)

end CatLib.MoritaClassification.Flat.X6
