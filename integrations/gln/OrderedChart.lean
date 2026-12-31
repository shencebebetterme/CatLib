/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:26:38 +08:00
-/
import integrations.gln.OrderedProjection
import Lean.Util.CollectAxioms

/-! # A single finite cover for the ordered sphere group with its interval action -/

noncomputable section
namespace CatLib.Frobenius.Gln.Bands
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open ArtinBraid BraidPadding External.Companion Growth Growth.Association
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 320000

variable {n : ℕ}

variable {m : ProfiniteInt₃} {f : F2}

open Braids Sphere
variable {r : ℕ}

variable {s : Pencils.Operator}

theorem compare_acts (a : Pencils.Spec m f s) {u : Whole (n+1) →ₜ* Whole (n+1)}
    (e : Acts m f u) (x) : forget n (u x) = s n (forget n x) := by
  let p := forget n
  have k (i : ℕ) (hi : i < n) :
      p (u (strands (n+1) i)) = s n (p (strands (n+1) i)) := by
    rw [e i hi,show p (strands (n+1) i) = _ from forget_letter i hi,a.generator n i hi]
    have y : p (yy (strands (n+1)) i) = yy (sq n) i :=
      map_yy p.toMonoidHom (fun j hj => forget_letter j hj) i hi.le
    change p ((ev (yy (strands (n+1)) i) (strands (n+1) i ^ 2) f)⁻¹ *
      lp (strands (n+1) i) m * ev _ _ f) = _
    rw [map_mul,map_mul,map_inv,ev_map,lp_map,y,map_pow,
      show p (strands (n+1) i) = _ from forget_letter i hi]
    rfl
  have eq : (p.toMonoidHom.comp u.toMonoidHom).comp Hat.of =
      ((s n).toMonoidHom.comp p.toMonoidHom).comp Hat.of := by
    apply PresentedGroup.ext
    intro i
    change p (u (Hat.of (generator (n+1) i))) = s n (p (Hat.of (generator _ i)))
    rw [← letter_rev i]
    exact k _ (by omega)
  exact hat_ext (p.continuous.comp u.continuous) ((s n).continuous.comp p.continuous)
    (fun g => DFunLike.congr_fun eq g) x

theorem quotient_apply (x : completion (Association.Pure (n+1))) :
    (quotient n x).val = forget n (embed (n+1) x) := rfl

theorem spec_apply (a : Pencils.Spec m f s) (x : Pencils.Pure n) :
    (a.pure n x).val = s n x.val := rfl

theorem compare_pure (a : Pencils.Spec m f s)
    {v : completion (Association.Pure (n+1)) ≃ₜ* completion (Association.Pure (n+1))}
    (t : Restricts m f (Association.Pure (n+1)) v) (x : completion (Association.Pure (n+1))) :
    quotient n (v x) = a.pure n (quotient n x) := by
  obtain ⟨u,e,r⟩ := t
  apply Subtype.ext
  rw [spec_apply,quotient_apply,quotient_apply]
  exact (congrArg (forget n) (show embed (n+1) (v x) = u (embed (n+1) x) from r x)).trans
    (compare_acts a e (embed (n+1) x))

open CatLib.Frobenius.Pencil

def downstream (D : Pencil.Chart fx (Pencils.Pure n))
    (q : Pencils.Pure n →ₜ* completion (Ordered r (n+1))) (s : Surjective q) :
    Pencil.Chart fx (completion (Ordered r (n+1))) where
  sheet := D.sheet
  index := D.index
  op := D.op
  map := q.comp D.map
  onto := s.comp D.onto
  kill g c i e := (congrArg q (D.kill g c i e)).trans (map_one q)

theorem chart (r n : ℕ) : ∃ D : Pencil.Chart fx (completion (Ordered r (n+1))),
    ∀ {m f}, IsGrothendieckTeichmullerPair m f → (∃ b, m = b^r) →
    ∃ σ : completion (Ordered r (n+1)) →ₜ* completion (Ordered r (n+1)),
      Surjective σ ∧ Association.Act (ordered r (n+1)) f σ ∧ D.Compatible (act m f).toMonoidHom σ.toMonoidHom := by
  obtain ⟨D,k⟩ := Pencils.chart n
  obtain ⟨q,b,hq⟩ := factor r n
  refine ⟨downstream D q b,?_⟩
  intro m f h bm
  obtain ⟨s,a⟩ := Pencils.exists_spec h
  obtain ⟨σ,l,c,v,t,e⟩ := lift_action h (n+1) bm
  have z (y) : q (a.pure n y) = σ (q y) := by
    obtain ⟨x,rfl⟩ := onto n y
    rw [← compare_pure a t,hq,hq,e]
  obtain ⟨u,w,p⟩ := k h a
  refine ⟨σ,l,c,u,q w,fun g => ?_⟩
  obtain ⟨d,r,y⟩ := p g
  refine ⟨d,r,?_⟩
  change q (D.map d) = q w * σ (q (D.map g)) * (q w)⁻¹
  rw [y,map_mul,map_mul,map_inv,← z]
  rfl

open Lean in
run_cmd do
  for name in [``comb_injective, ``onto, ``factor,
      ``compare_pure, ``chart] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Bands
