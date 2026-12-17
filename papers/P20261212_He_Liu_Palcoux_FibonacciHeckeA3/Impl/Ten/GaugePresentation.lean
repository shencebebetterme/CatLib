/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Digon
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeOrbit
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeChange

/-! # From three Fibonacci frames to the regular path presentation

Use the Fibonacci form of the action on each increasing string.
Every elementary entry belongs to a square or digon. After initial
local choices, the comparison equations normalize all the orbits
simultaneously. No braid bases are supplied as input.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge

open CategoryTheory MonoidalCategory Actions Fibonacci Orbit
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (K : ∀ c, Fibonacci.Local (H.e (generator c)).rep)

local notation "V" => atLabel H.e

private def L (c : Color) (x y : Label) (a : Asc (Exchange.left c) x y) :
    Fibonacci.Left (H.e (generator c)).rep (V x) (V y) :=
  ⟨K c,eqToIso (congrArg (atLabel H.e) a.1.symm) ≪≫
    left_iso H c x (by rw [a.1]; exact a.2.2)⟩

private def R (r : Color) (x y : Label) (a : Asc (rank24.mate r) x y) :
    Fibonacci.Right (H.e (generator r)).rep (V x) (V y) :=
  ⟨K r,eqToIso (congrArg (atLabel H.e) a.1.symm) ≪≫
    right_iso H r x (by rw [a.1]; exact a.2.2)⟩

private def ls (c : Color) : Strings V (fun x => (H.e (generator c)).rep ⊗ V x) (Exchange.left c) :=
  ⟨fun x y a => (L H K c x y a).up,fun x y a => (L H K c x y a).down,
    fun x y a => (L H K c x y a).loop,left_all c⟩

private def rs (r : Color) : Strings V (fun x => V x ⊗ (H.e (generator r)).rep) (rank24.mate r) :=
  ⟨fun x y a => (R H K r x y a).up,fun x y a => (R H K r x y a).down,
    fun x y a => (R H K r x y a).loop,right_all r⟩

private def holds (c r : Color) (k : ℂˣ) : Info → Prop
  | (x,x',y,y',n,s,t) =>
    ∀ (a : rgt r x x') (b : y' ∈ fwd (some c) x') (d : y ∈ fwd (some c) x) (e : rgt r y y'),
      Fibonacci.Entry ((ls H K c).pick x y d) ((rs H K r).pick x x' a)
        ((ls H K c).pick x' y' b) ((rs H K r).pick y y' e)
        (val s * ↑(k ^ n)) (val t * ↑(k ^ (-n)))

private theorem square_entries (c r : Color) (m n p q : Label)
    (a : Asc (Exchange.left c) m n) (b : Asc (rank24.mate r) m p)
    (s : Asc (Exchange.left c) p q) (t : Asc (rank24.mate r) n q)
    (k : ℂˣ) (h : Fibonacci.Square (L H K c m n a) (R H K r m p b)
      (L H K c p q s) (R H K r n q t) k) :
    ∀ i ∈ four m n p q, holds H K c r k i := by
  intro i hi
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [holds] <;> intro A B D E
  · rw [Strings.pick_up _ _ _ a D,Strings.pick_up _ _ _ b A,
      Strings.pick_up _ _ _ s B,Strings.pick_up _ _ _ t E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.mm
  · rw [Strings.pick_down _ _ _ a D,Strings.pick_up _ _ _ t A,
      Strings.pick_down _ _ _ s B,Strings.pick_up _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nm
  · rw [Strings.pick_loop _ _ _ a D,Strings.pick_up _ _ _ t A,
      Strings.pick_loop _ _ _ s B]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.ns
  · rw [Strings.pick_up _ _ _ s D,Strings.pick_down _ _ _ b A,
      Strings.pick_up _ _ _ a B,Strings.pick_down _ _ _ t E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.pm
  · rw [Strings.pick_up _ _ _ s D,Strings.pick_loop _ _ _ b A,
      Strings.pick_loop _ _ _ t E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.ps
  · rw [Strings.pick_down _ _ _ s D,Strings.pick_down _ _ _ t A,
      Strings.pick_down _ _ _ a B,Strings.pick_down _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.qmm
  · rw [Strings.pick_loop _ _ _ s D,Strings.pick_down _ _ _ t A,
      Strings.pick_loop _ _ _ a B]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.qsm
  · rw [Strings.pick_down _ _ _ s D,Strings.pick_loop _ _ _ t A,
      Strings.pick_loop _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.qms
  · rw [Strings.pick_loop _ _ _ s D,Strings.pick_loop _ _ _ t A]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.qss

private theorem digon_entries (c r : Color) (m n : Label)
    (a : Asc (Exchange.left c) m n) (b : Asc (rank24.mate r) m n)
    (k : ℂˣ) (h : Fibonacci.Digon (L H K c m n a) (R H K r m n b) k) :
    ∀ i ∈ two m n, holds H K c r k i := by
  intro i hi
  simp only [two,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [holds] <;> intro A B D E
  · rw [Strings.pick_up _ _ _ a D,Strings.pick_up _ _ _ b A,
      Strings.pick_down _ _ _ a B,Strings.pick_down _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.mm
  · rw [Strings.pick_up _ _ _ a D,Strings.pick_up _ _ _ b A,
      Strings.pick_loop _ _ _ a B,Strings.pick_loop _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.mn
  · rw [Strings.pick_loop _ _ _ a D,Strings.pick_loop _ _ _ b A,
      Strings.pick_down _ _ _ a B,Strings.pick_down _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nm
  · rw [Strings.pick_down _ _ _ a D,Strings.pick_down _ _ _ b A,
      Strings.pick_up _ _ _ a B,Strings.pick_up _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nmm
  · rw [Strings.pick_down _ _ _ a D,Strings.pick_loop _ _ _ b A,
      Strings.pick_loop _ _ _ a B,Strings.pick_up _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nms
  · rw [Strings.pick_loop _ _ _ a D,Strings.pick_down _ _ _ b A,
      Strings.pick_up _ _ _ a B,Strings.pick_loop _ _ _ b E]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nsm
  · rw [Strings.pick_loop _ _ _ a D,Strings.pick_loop _ _ _ b A]
    simpa [val,Z.one,Fibonacci.alpha,ls,rs] using h.nss

private theorem orbit_scalar (c r : Color) (m : Label) : ∃ k : ℂˣ, base c r m = m →
    ∀ i ∈ orbit c r m, holds H K c r k i := by
  by_cases eq : base c r m = m
  · obtain ⟨a,b,f⟩ := corners c r m eq
    by_cases e : Exchange.left c m = rank24.mate r m
    · rw [← e] at b
      let : Simple (V m) := Simple.of_iso (atIso H.e H.unit m)
      let : Simple (V (Exchange.left c m)) := Simple.of_iso (atIso H.e H.unit _)
      have apart : ∀ u : V m ⟶ V (Exchange.left c m), u = 0 := by
        intro u
        by_contra nz
        let := isIso_of_hom_simple nz
        have v : Nonempty ((H.e m).rep ≅ (H.e (Exchange.left c m)).rep) :=
          ⟨(atIso H.e H.unit m).symm ≪≫ asIso u ≪≫ atIso H.e H.unit _⟩
        have j := SimpleClass.of_eq_iff.mpr v
        rw [SimpleClass.of_rep,SimpleClass.of_rep] at j
        exact (ne_of_lt a.2.2) (congrArg rank24.height (H.e.injective j))
      obtain ⟨k,h⟩ := Fibonacci.digon (L H K c _ _ a) (R H K r _ _ b) apart
      refine ⟨k,fun _ => ?_⟩
      simp only [orbit,ite_eq_left e]
      exact digon_entries H K c r _ _ a b _ h
    obtain ⟨s,t⟩ := f.resolve_left e
    let : Simple (V (Exchange.left c (rank24.mate r m))) := Simple.of_iso (atIso H.e H.unit _)
    obtain ⟨k,h⟩ := Fibonacci.square (L H K c _ _ a) (R H K r _ _ b)
      (L H K c _ _ s) (R H K r _ _ t) rfl rfl
    refine ⟨k,fun _ => ?_⟩
    simp only [orbit,ite_eq_right e]
    exact square_entries H K c r _ _ _ _ a b s t _ h
  exact ⟨1,fun e => False.elim (eq e)⟩

private def leftEdges : LeftEdges H.e where
  into c x y := if h : y ∈ fwd (some c) x then ((ls H K c).pick x y h).i else 0
  out c x y := if h : y ∈ fwd (some c) x then ((ls H K c).pick x y h).p else 0
  split c x y h := by
    rw [dite_eq_left h,dite_eq_left h]
    exact ((ls H K c).pick x y h).split

private def rightEdges : RightEdges H.e where
  into r x y := if h : rgt r x y then ((rs H K r).pick x y h).i else 0
  out r x y := if h : rgt r x y then ((rs H K r).pick x y h).p else 0
  split r x y h := by
    rw [dite_eq_left h,dite_eq_left h]
    exact ((rs H K r).pick x y h).split

include K in
/-- Only the three independent single-color Fibonacci forms are used here. -/
theorem local_exists : Nonempty (Local H.e) := by
  choose q h using orbit_scalar H K
  have entries (c r : Color) (x x' y y' : Label)
      (a : rgt r x x') (b : y' ∈ fwd (some c) x') (d : y ∈ fwd (some c) x) (f : rgt r y y') :=
    h c r _ (stable c r x) _ (Orbit.mem c r x x' y y' a b d f) a b d f
  refine ⟨⟨rightEdges H K,leftEdges H K,q,?_,?_⟩⟩
  · intro c r x x' y y' a b d f
    simp only [leftEdges,rightEdges,dite_eq_left a,dite_eq_left b,dite_eq_left d,dite_eq_left f]
    exact (entries c r x x' y y' a b d f).front
  intro c r x x' y y' a b d f
  simp only [leftEdges,rightEdges,dite_eq_left a,dite_eq_left b,dite_eq_left d,dite_eq_left f]
  exact (entries c r x x' y y' a b d f).back

/-- The regular Hecke presentation follows from the single-color forms. -/
theorem presentation (loc : ∀ c, Nonempty (Fibonacci.Local (H.e (generator c)).rep)) :
    Nonempty (Presentation H.e H.unit) := by
  obtain ⟨D⟩ := local_exists H (fun c => (loc c).some)
  exact of_local H D

end CatLib.MoritaClassification.RankTen.Path.Gauge
