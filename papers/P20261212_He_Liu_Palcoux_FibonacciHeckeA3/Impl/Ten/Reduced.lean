/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Slide
public import CatLib.FusionCategory.CondensableOrder

/-! # Normalization on reduced paths

An inclusion of the root path of a reduced word is invertible by the
dimension equality. It identifies the word with the required simple
and provides the canonical normalization at the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {M : Model C} {a b : Shape} {A B : C}

def rho (M : Model C) (A : C) : A ⊗ M.V 0 ≅ A := A ◁ᵢ M.unit ≪≫ ρ_ A
def lam (M : Model C) (A : C) : M.V 0 ⊗ A ≅ A := M.unit ▷ᵢ A ≪≫ λ_ A

namespace Rows
variable (s : Rows M a A) (t : Rows M b B)

def change (e : A ≅ B) : Rows M a B where
  inc x y p := s.inc x y p ≫ e.hom ▷ M.V x
  proj x y p := e.inv ▷ M.V x ≫ s.proj x y p
  dual := by
    intro x y p q u v
    rw [Category.assoc,← Category.assoc (e.hom ▷ _),← comp_whiskerRight,
      Iso.hom_inv_id,id_whiskerRight,Category.id_comp,s.dual _ _ _ _ u v]
  front := by
    intro r x x' y' p hr hp
    calc
      _ = (s.inc x' y' p ≫ A ◁ M.rin r x x' ≫ (α_ A (M.V x) (M.gen r)).inv) ≫
        (e.hom ▷ M.V x) ▷ M.gen r := by
          rw [Category.assoc,← whisker_exchange_assoc e.hom (M.rin _ _ _)]
          monoidal
      _ = _ := by
        rw [s.front _ _ _ _ _ hr hp,pool_comp]
        apply pool_eq
        intro i _
        rw [Linear.smul_comp,comp_whiskerRight,Category.assoc]
  back := by
    intro r x x' y' p hr hp
    calc
      _ = (e.inv ▷ M.V x) ▷ M.gen r ≫ ((α_ A (M.V x) (M.gen r)).hom ≫
          A ◁ M.rout r x x' ≫ s.proj x' y' p) := by
            rw [whisker_exchange_assoc e.inv (M.rout _ _ _)]
            monoidal
      _ = _ := by
        rw [s.back _ _ _ _ _ hr hp,comp_pool]
        apply pool_eq
        intro i _
        rw [Linear.comp_smul,comp_whiskerRight,Category.assoc]

theorem norm_inc {Y : C} (g : Y ⟶ A) :
    g ≫ (rho M A).inv = (rho M Y).inv ≫ g ▷ M.V 0 := by
  simp only [rho,Iso.trans_inv,whiskerLeftIso_inv]
  rw [Category.assoc,whisker_exchange g M.unit.inv]
  monoidal

theorem norm_proj {Y : C} (g : Y ⟶ A) :
    g ▷ M.V 0 ≫ (rho M A).hom = (rho M Y).hom ≫ g := by
  simp only [rho,Iso.trans_hom,whiskerLeftIso_hom]
  rw [← whisker_exchange_assoc g M.unit.hom]
  monoidal

structure Reduced (M : Model C) (a : Shape) (z : Label) (p : Trail)
    extends Rows M a (M.V z) where
  path : ok a 0 z p
  first : inc 0 z p = (rho M (M.V z)).inv
  last : proj 0 z p = (rho M (M.V z)).hom

/-- The root inclusion identifies a reduced word with its final label. -/
def reduce (z : Label) (p : Trail) (hz : ok a 0 z p)
    (dim : fusionFPDim ℂ A = fusionFPDim ℂ (M.V z)) : Reduced M a z p := by
  let i := s.inc 0 z p
  let j := s.proj 0 z p
  have h : i ≫ j = 𝟙 _ := (s.dual _ _ _ _ hz hz).trans (ite_eq_left rfl)
  let : IsSplitMono i := ⟨⟨j,h⟩⟩
  let : IsIso i := isIso_of_splitMono_of_fusionFPDim ℂ i
    (dim.symm.trans (fusionFPDim_iso ℂ (rho M A)).symm)
  let g := asIso i ≪≫ rho M A
  refine ⟨s.change g.symm,hz,?_,?_⟩
  · change i ≫ g.inv ▷ M.V 0 = _
    rw [show i = g.hom ≫ (rho M A).inv by simp [g],norm_inc,Category.assoc,
      ← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.comp_id]
  change g.hom ▷ M.V 0 ≫ j = _
  have e : (rho M (M.V z)).inv ≫ g.hom ▷ M.V 0 = i := by
    rw [← norm_inc]
    simp [g]
  apply (cancel_epi (rho M (M.V z)).inv).mp
  rw [← Category.assoc,e,h,Iso.inv_hom_id]

private theorem single (r : Color) (x y : Label) (h : rgt r x y) (inv : Bool) :
    slide inv r (.leaf none) x y y .tip = [⟨x,.tip,Z.one⟩] := by
  simp [slide,cross,fwd,h]

def empty (M : Model C) : Rows M (.leaf none) (M.V 0) where
  inc x y _ := if h : y = x then eqToHom (congrArg M.V h) ≫ (lam M (M.V x)).inv else 0
  proj x y _ := if h : y = x then (lam M (M.V x)).hom ≫ eqToHom (congrArg M.V h.symm) else 0
  dual := by
    intro x y p q hp hq
    cases p with
    | node => contradiction
    | tip =>
      cases q with
      | node => contradiction
      | tip =>
        have eq : y = x := by simpa [ok,fwd] using hp
        subst y
        simp
  front := by
    intro r x x' y p h hp
    cases p with
    | node => contradiction
    | tip =>
      have eq : y = x' := by simpa [ok,fwd] using hp
      subst y
      rw [single r _ _ h]
      simp [pool,standard,val,Z.one,lam]
      rw [← whisker_exchange_assoc M.unit.inv (M.rin _ _ _)]
      monoidal
  back := by
    intro r x x' y p h hp
    cases p with
    | node => contradiction
    | tip =>
      have eq : y = x' := by simpa [ok,fwd] using hp
      subst y
      rw [single r _ _ h]
      simp [pool,standard,val,Z.one,lam]
      rw [whisker_exchange_assoc M.unit.hom (M.rout _ _ _)]
      monoidal

theorem eq_lam_rho (M : Model C) : (lam M (M.V 0)).hom = (rho M (M.V 0)).hom := by
  apply (cancel_mono M.unit.hom).mp
  simp only [lam,rho,Iso.trans_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  rw [Category.assoc,Category.assoc,← leftUnitor_naturality,← rightUnitor_naturality,
    whisker_exchange_assoc,unitors_equal]

def emptyReduced (M : Model C) : Reduced M (.leaf none) 0 .tip where
  toRows := empty M
  path := rfl
  first := by
    have e := Iso.ext (eq_lam_rho M)
    simp [empty,e]
  last := by simp [empty,eq_lam_rho]

theorem root_pair {x y : Label} {u : Trail} (r : Reduced M b x u) (p : Trail) :
    s.proj x y p ▷ M.V 0 =
      (s.join r.toRows).proj 0 y (.node x p u) ≫ (rho M (M.V y)).inv := by
  apply (cancel_mono (rho M (M.V y)).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,norm_proj]
  change _ = (α_ A (M.V x) (M.V 0)).hom ≫ A ◁ r.toRows.proj 0 x u ≫ s.proj x y p
  rw [r.last]
  simp only [rho,Iso.trans_hom,whiskerLeftIso_hom]
  monoidal

end Rows

/-- The only recoupling data are the elementary interchanges. -/
abbrev Edges (M : Model C) := ∀ c, Rows M (.leaf (some c)) (M.gen c)

abbrev Family (M : Model C) := ∀ i, Rows.Reduced M (block i) (label i) (root i)

def family (E : Edges M) (dim : ∀ c, fusionFPDim ℂ (M.gen c) = φ)
    (dp : fusionFPDim ℂ (M.V 18) = φ^4) (dq : fusionFPDim ℂ (M.V 21) = φ^5) :
    Family M
  | 0 => Rows.emptyReduced M
  | 1 =>
    ((E s₂).join ((E s₃).join ((E s₁).join (E s₂)))).reduce 18 (root 1)
      (routes 1).2.2 (by simp only [fusionFPDim_tensor,dim,dp]; ring)
  | 2 =>
    ((E s₁).join ((E s₂).join ((E s₃).join ((E s₂).join (E s₁))))).reduce 21 (root 2)
      (routes 2).2.2 (by simp only [fusionFPDim_tensor,dim,dq]; ring)

end CatLib.MoritaClassification.RankTen.Path
