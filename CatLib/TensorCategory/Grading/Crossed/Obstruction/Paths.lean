/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:58:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemTranslation
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # The scalar discrepancy in Galindo's four-line diagram -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}

def longPath (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (e : g*n = j) (v : n*b = i) :
    (P.R g i).obj ((P.R h o).obj (P.factor l b)) ≅
      (P.factor g h ⊗ P.factor m l) ⊗ P.factor j b :=
  (P.R g i).mapIso (P.omegaAt b q u) ≪≫
    (P.translation g i).δ (P.factor h l) (P.factor n b) ≪≫
    whiskerLeftIso _ (P.omegaAt b e v) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.omegaAt l p q) _

def shortPath (b : G) (p : g*h = m) (u : l*b = o) (d : m*l = j) (w : h*o = i) :
    (P.R g i).obj ((P.R h o).obj (P.factor l b)) ≅
      (P.factor g h ⊗ P.factor m l) ⊗ P.factor j b :=
  P.compose o p w (P.factor l b) ≪≫ whiskerLeftIso _ (P.omegaAt b d u) ≪≫ (α_ _ _ _).symm

theorem pentagon_iff (hP : P.Compatible) :
    P.Coherent ↔ ∀ {g h l m n o i j : G} (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i),
      P.longPath b p q u e v = P.shortPath b p u d w := by
  constructor
  · intro H g h l m n o i j b p q u d e v w
    apply Iso.ext
    have a := H.pentagon b p q u d e v w
    simpa only [longPath,shortPath,compose,FactorTranslation.right,pass,FactorTrees.insert,
      Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Iso.refl_hom,
      Functor.mapIso_hom,whiskerLeft_id,comp_id,assoc] using! a
  · intro H
    refine ⟨hP,?_⟩
    intro g h l m n o i j b p q u d e v w
    have a := congrArg Iso.hom (H b p q u d e v w)
    simpa only [longPath,shortPath,compose,FactorTranslation.right,pass,FactorTrees.insert,
      Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Iso.refl_hom,
      Functor.mapIso_hom,whiskerLeft_id,comp_id,assoc] using! a

variable {k : Type*} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
def Defect (c : G → G → G → G → kˣ) : Prop :=
  ∀ {g h l m n o i j : G} (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i),
    (P.shortPath b p u d w).hom = (c g h l b : k) • (P.longPath b p q u e v).hom

theorem factor_scalars (s : Function.Bijective (algebraMap k (End (𝟙_ D)))) {X : D}
    (t : IsTensorInvertible X) : Function.Bijective (algebraMap k (End X)) := by
  let := t.isEquivalence_tensorRight
  exact bijective_algebraMap_end_of_iso (λ_ X)
    ((bijective_algebraMap_end_map_iff k (tensorRight X) (Functor.FullyFaithful.ofFullyFaithful _)
      (𝟙_ D)).mpr s)

omit [Preadditive D] [MonoidalPreadditive D] in
theorem source_inv (g h l b o i : G) :
    IsTensorInvertible ((P.R g i).obj ((P.R h o).obj (P.factor l b))) := by
  have t (x y : G) {X : D} (a : IsTensorInvertible X) : IsTensorInvertible ((P.R x y).obj X) := by
    let := (P.core x).toMonoidal
    exact (a.map (P.twist x)).tensor (P.inv x y)
  exact t g i (t h o (P.inv l b))

theorem defect_exists (s : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    ∃ c : G → G → G → G → kˣ, P.Defect c := by
  have a (g h l b : G) := exists_unit_smul_iso
    (factor_scalars s (P.source_inv g h l b (l*b) (h*(l*b))))
    (P.shortPath b (rfl : g*h = g*h) rfl (mul_assoc g h l) rfl)
    (P.longPath b rfl rfl rfl rfl (mul_assoc h l b))
  refine ⟨fun g h l b => (a g h l b).choose,?_⟩
  intro g h l m n o i j b p q u d e v w
  cases p; cases q; cases u; cases e; cases w
  exact (a g h l b).choose_spec

end CatLib.CrossedSystem
