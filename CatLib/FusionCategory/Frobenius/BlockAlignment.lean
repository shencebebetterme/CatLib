/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:21:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StandardCyclic

/-! # Simultaneous reordering inside each of four disks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}


def besideBraid (f : GroupOn n) (g : GroupOn m) : GroupOn (n+m) :=
  front n m f * back n m g

omit [Fintype I] in
theorem beside_match {u u' : Fin n → I} {v v' : Fin m → I} {f : GroupOn n} {g : GroupOn m}
    (hf : u' ∘ endpointPerm _ f = u) (hg : v' ∘ endpointPerm _ g = v) :
    concat u' v' ∘ endpointPerm _ (besideBraid f g) = concat u v := by
  rw [besideBraid,map_mul]
  change (concat u' v' ∘ endpointPerm _ (front _ _ f)) ∘ endpointPerm _ (back _ _ g) = _
  rw [match_front,hf,match_back,hg]

theorem beside_action {u u' : Fin n → I} {v v' : Fin m → I} {X Y : C}
    {i : X ⟶ word F u} {j : Y ⟶ word F u'} {t : X ⟶ Y} {f : GroupOn n} {g : GroupOn m}
    (h : i ≫ block F u u' f = t ≫ j) (hg : v' ∘ endpointPerm _ g = v) :
    (i ▷ word F v ≫ (concatIso F u v).hom) ≫
      block F (concat u v) (concat u' v') (besideBraid f g) =
    (t ⊗ₘ block F v v' g) ≫ j ▷ word F v' ≫ (concatIso F u' v').hom := by
  have he := match_back u v' g
  rw [hg] at he
  rw [besideBraid,block_mul F _ _ _ _ _ he,Category.assoc,
    ← Category.assoc (concatIso F _ _).hom,back_action F _ _ hg,Category.assoc,front_action,
    whisker_exchange_assoc,← comp_whiskerRight_assoc,h,comp_whiskerRight,Category.assoc,
    MonoidalCategory.tensorHom_def',Category.assoc,← whisker_exchange_assoc,← whisker_exchange_assoc]

theorem beside_first {u u' : Fin n → I} {v v' : Fin m → I} {f : GroupOn n} {g : GroupOn m}
    (hg : v' ∘ endpointPerm _ g = v) :
    (concatIso F u v).hom ≫ block F (concat u v) (concat u' v') (besideBraid f g) =
      (block F u u' f ⊗ₘ block F v v' g) ≫ (concatIso F u' v').hom := by
  simpa using beside_action F (i := 𝟙 _) (j := 𝟙 _) (t := block F u u' f) (f := f)
    (by simp) hg

variable {j : ℕ}
theorem beside_commutes (f : GroupOn n) (g : GroupOn m) (h : GroupOn l) (k : GroupOn j) :
    let G := besideBraid (besideBraid (besideBraid f g) h) k
    Commute (loopZero n m l j) G ∧ Commute (loopOne n m l j) G := by
  let H := inside (fun _ : Fin n => ()) (fun _ : Fin m => ())
    (fun _ : Fin l => ()) (fun _ : Fin j => ())
  let X := front (n+m+l) j (front (n+m) l (front n m f))
  let Y := front (n+m+l) j (front (n+m) l (back n m g))
  let Z := front (n+m+l) j (back (n+m) l h)
  let S := back (n+m+l) j k
  have unit {t : ℕ} (p : GroupOn t) : p ∈ stabilizer (fun _ : Fin t => ()) :=
    show (fun _ : Fin t => ()) ∘ endpointPerm _ p = (fun _ => ()) from rfl
  have hx : X ∈ H := .inl ⟨_,.inl ⟨_,.inl ⟨_,unit f,rfl⟩,rfl⟩,rfl⟩
  have hy : Y ∈ H := .inl ⟨_,.inl ⟨_,.inr ⟨_,unit g,rfl⟩,rfl⟩,rfl⟩
  have hz : Z ∈ H := .inl ⟨_,.inr ⟨_,unit h,rfl⟩,rfl⟩
  have hs : S ∈ H := .inr ⟨_,unit k,rfl⟩
  simp only [besideBraid,map_mul]
  exact ⟨(((zero_inside hx).mul_right (zero_inside hy)).mul_right
      (zero_inside hz)).mul_right (zero_inside hs),
    (((one_inside hx).mul_right (one_inside hy)).mul_right
      (one_inside hz)).mul_right (one_inside hs)⟩

open Spelling
theorem align_action {a b d e : Index I}
    (u u' : Spelling a) (v v' : Spelling b) (x x' : Spelling d) (y y' : Spelling e) :
    ∃ g : GroupOn (a.1+b.1+d.1+e.1),
      joined u'.seq v'.seq x'.seq y'.seq ∘ endpointPerm _ g = joined u.seq v.seq x.seq y.seq ∧
      Commute (loopZero a.1 b.1 d.1 e.1) g ∧ Commute (loopOne a.1 b.1 d.1 e.1) g ∧
      (fourIso u.seq v.seq x.seq y.seq F).hom ≫ block F (joined u.seq v.seq x.seq y.seq) (joined u'.seq v'.seq x'.seq y'.seq) g =
        (align F u u' v v' x x' y y').hom ≫ (fourIso u'.seq v'.seq x'.seq y'.seq F).hom := by
  obtain ⟨h₀,h₁⟩ := beside_commutes (path u u') (path v v') (path x x') (path y y')
  exact ⟨_,beside_match (beside_match (beside_match (match_path u u') (match_path v v'))
    (match_path x x')) (match_path y y'),h₀,h₁,
    beside_action F (beside_action F (beside_first F (match_path v v')) (match_path x x'))
      (match_path y y')⟩

end CatLib.Frobenius.Disk
