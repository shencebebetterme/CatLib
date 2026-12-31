/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:20:11 +08:00
-/
import integrations.gln.TranslatedAction
import Lean.Util.CollectAxioms

/-! # The interval formula before imposing sphere relations -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Disk.Intervals Braids Sphere
variable {r : ℕ}

def letterAt (n : ℕ) := Hat.of ∘ Disk.strand n

theorem right_artin (n : ℕ) : Artin (letterAt n) n := Double.map_artin Hat.of (Disk.strand_artin n)

def embed (n : ℕ) : completion (Pure n) →ₜ* Whole n := Hat.map (Pure n).subtype

theorem faithful (n : ℕ) : Injective (embed n) := by
  apply P1.p1_all.lex (Pure n) _ _ (Pure n).subtype_injective
  left
  rw [Subgroup.range_subtype]
  infer_instance

theorem include_intervals (n : ℕ) : Maps (embed n) (pureLine n) (fromRight (right_artin n)) := by
  intro i j
  have q : embed n ((pureLine n).t i j) = Hat.of (band n i j).val :=
    Hat.lift_of _ (band n i j)
  rw [q,band_val,Double.arc,Double.map_twist]
  rfl

theorem pure_coherent (n : ℕ) (w : PentagonWord f) : Coherent (pureLine n) f :=
  (include_intervals n).backward (faithful n) (coherent (right_artin n) w)

theorem ordered_coherent (n r : ℕ) (w : PentagonWord f) : Coherent (ordered r n) f :=
  Maps.forward (p := project r n) (fun _ _ => rfl) (pure_coherent n w)

theorem shifted (n i : ℕ) (e : i < n-1) : letters (letterAt n) n 0 i = strands n i := by
  rw [letters,letterAt,comp_apply,strands,Braids.letter_of_lt e,Disk.strand,dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem pure_act (u : IsGrothendieckTeichmullerPair m f)
    {v : completion (Pure n) ≃ₜ* completion (Pure n)} (t : Restricts m f (Pure n) v)
    (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) :
    split (pureLine n) f 0 i j * v ((pureLine n).t i j) =
      lp ((pureLine n).t i j) m * split (pureLine n) f 0 i j := by
  obtain ⟨α,h,e⟩ := t
  have q : Formula m f n (letterAt n) α := by
    intro k hk
    have d : yy (letters (letterAt n) n 0) k = yy (strands n) k :=
      Braids.map_yy (MonoidHom.id _) (s := letters (letterAt n) n 0) (shifted n) k hk.le
    rw [shifted n k hk,h k hk,sa,sa,shifted n k hk,d]
  apply faithful n
  have c (x) : embed n (v x) = α (embed n x) := e _
  rw [map_mul,map_mul,c,lp_map,(include_intervals n).regroup,include_intervals n i j]
  exact acts u (right_artin n) q ij jn

end CatLib.Frobenius.Gln.Bands
