/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:29 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Stokes

/-! # Vertex gauge symmetry and its boundary phase

The two-sided transgression prism computes the exact change in an open
state under local gauge transformations. On a closed complex this proves
gauge invariance before summing. No commutativity of the gauge group
is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon Structural
open scoped Classical
variable {G A V : Type*} [Group G] [CommGroup A]
    {g : FieldData V G} {C : Chain V}

/-- Change local frames while keeping the unused entries fixed. -/
def act (C : Chain V) (s : V → G) (g : FieldData V G) : FieldData V G :=
  fun x y => if Edge C x y then (s x)⁻¹ * g x y * s y else g x y

theorem act_edge (s : V → G) {x y : V} (e : Edge C x y) :
    act C s g x y = (s x)⁻¹ * g x y * s y := ite_eq_left e

theorem Flat.act (h : Flat C g) (s : V → G) : Flat C (StateSum.act C s g) := by
  intro c hc i j l
  rw [act_edge s (.of_mem hc i j),act_edge s (.of_mem hc j l),act_edge s (.of_mem hc i l)]
  simp [mul_assoc,← h c hc i j l]

theorem Legal.act (h : Legal C g) (s : V → G) : Legal C (StateSum.act C s g) := by
  refine ⟨h.flat.act s,fun x y ne e => ?_⟩
  rw [StateSum.act,ite_eq_right e,h.outside _ _ ne e]

theorem act_mul (C : Chain V) (s t : V → G) (g : FieldData V G) :
    act C t (act C s g) = act C (s*t) g := by
  funext x y
  by_cases h : Edge C x y <;> simp [act,h,mul_assoc]

@[simp] theorem act_one (C : Chain V) (g : FieldData V G) : act C 1 g = g := by
  funext x y
  simp [act]

def changeFrame (C : Chain V) (s : V → G) : Equiv.Perm (Color C G) where
  toFun f := ⟨_,f.property.act s⟩
  invFun f := ⟨_,f.property.act s⁻¹⟩
  left_inv f := Subtype.ext ((act_mul C s s⁻¹ f.val).trans (by simp))
  right_inv f := Subtype.ext ((act_mul C s⁻¹ s f.val).trans (by simp))

def together (g l : FieldData V G) : FieldData V (G × G) := fun x y => (g x y,l x y)

theorem Flat.together {l : FieldData V G} (h : Flat C g) (e : Flat C l) :
    Flat C (StateSum.together g l) :=
  fun c hc i j m => Prod.ext (h c hc i j m) (e c hc i j m)

variable (M : Model G A) (s : V → G)
local notation "L" => MonoidHom.fst G G
local notation "R" => MonoidHom.snd G G

/-- Prism joining the two boundary colorings across the gauge parameter. -/
def phase (s : V → G) (g l : FieldData V G) (t : Tet V) : A :=
  holonomy (Span.prism L R M.scalar (s (t 0))) (together g l) t

theorem phase_simplex (h : Flat C g) {c : Cell V} (hc : c ∈ C) :
    weight M (act C s g) c =
      weight M g c * orient c.pos (differential (phase M s g (act C s g)) c) := by
  let a := act C s g
  let f (i j : Fin 5) := together g a (c.v i) (c.v j)
  let b (i : Fin 5) := s (c.v i)
  have t (i j l) : f i l = f i j * f j l :=
    (h.together (h.act s) c hc i j l).symm
  have he : Span.target L R (b 0) (f 0 1) = b 1 := by
    change (g (c.v 0) (c.v 1))⁻¹ * s (c.v 0) * act C s g (c.v 0) (c.v 1) = _
    rw [act_edge s (.of_mem hc 0 1)]
    simp [mul_assoc,b]
  have q := Span.relative L R M.scalar M.cocycle (b 0) (f 0 1) (f 1 2) (f 2 3) (f 3 4)
  rw [he,← t 0 1 2,← t 1 2 3,← t 2 3 4] at q
  unfold weight
  rw [← orient_mul]
  apply congrArg (orient c.pos)
  rw [differential,← mul_div_assoc,eq_div_iff_mul_eq']
  refine Eq.trans ?_ (q.trans ?_)
  · rw [mul_comm]; rfl
  · rw [mul_comm _ (M.scalar _ _ _ _)]
    congr 1
    rw [mul_comm _ (Span.prism _ _ _ (b 1) _ _ _),
      mul_comm (Span.prism _ _ _ (b 0) (f 0 1) (f 1 2) _) _, ← mul_assoc]
    rfl

/-- On an arbitrary chain the transformation law is a boundary term. -/
theorem vertex_stokes (h : Flat C g) :
    amplitude M C (act C s g) = amplitude M C g * flux (phase M s g (act C s g)) C :=
  stokes _ _ _ C (fun _ hc => phase_simplex M s h hc)

theorem vertex_closed (t : Closed C) (h : Flat C g) :
    amplitude M C (act C s g) = amplitude M C g := by
  rw [vertex_stokes M s h,t.flux_one,mul_one]

theorem pure_gauge (t : Closed C) : amplitude M C (act C s 1) = 1 := by
  rw [vertex_closed M s t (by intro c hc i j l; simp)]
  have hw (c : Cell V) : weight M 1 c = 1 := by
    change orient c.pos (M.scalar 1 1 1 1) = _
    simp [M.normalized.one_left,orient]
  unfold amplitude
  rw [show weight M (1 : FieldData V G) = fun _ => 1 from funext hw]
  simp

end CatLib.TwoCategory.StateSum
