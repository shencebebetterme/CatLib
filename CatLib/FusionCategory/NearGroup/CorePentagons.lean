/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:26:58 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks

/-! # Translation identities for the four-slot core -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

local notation "L" => S.left R
local notation "T" => S.middle R
local notation "P" => S.right R
local notation "Z" => S.core R

theorem core_left (a : G) (i j k l : M) :
    (∑ p, ∑ q, L a i p * L a j q * Z p q k l) = ∑ t, Z i j k t * L a t l := by
  have eq := R.pentagon_at (ℓ a) X X X X X X X X u i j k l u X
    (fun y w q _ _ v _ => (S.left_star a y q v).1)
  simp only [S.sum_gx,S.sum_xxx] at eq
  exact eq

theorem core_middle (a : G) (i j k l : M) :
    (∑ p, ∑ q, T a i p * Z p j q l * L a q k) = ∑ t, Z i j k t * T a t l := by
  have eq := R.pentagon_at X (ℓ a) X X X X X X X u i j k u l X
    (fun _ _ _ _ v _ _ => ((S.gx ..).mp v).1)
  simp only [S.sum_gx,S.sum_xxx] at eq
  exact eq

theorem core_right (a : G) (i j k l : M) :
    (∑ p, ∑ q, P a i p * Z p j q l * T a q k) = ∑ t, T a j t * Z i t k l := by
  have eq := R.pentagon_at X X (ℓ a) X X X X X X i u j u k l X
    (fun _ _ _ _ v _ _ => ((S.xg ..).mp v).1)
  simp only [S.sum_xg,S.sum_xxx] at eq
  exact eq

theorem core_outer (a : G) (i j k l : M) :
    (∑ p, ∑ q, Z i j p q * P a q l * P a p k) = ∑ t, P a j t * Z i t k l := by
  have eq := R.pentagon_at X X X (ℓ a) X X X X X i j u u k l X
    (fun y w q v _ _ t => (S.right_star a y v t).1)
  simp only [S.sum_xg,S.sum_xxx] at eq
  exact eq

end CatLib.FusionMultiplicity.NearGroup
