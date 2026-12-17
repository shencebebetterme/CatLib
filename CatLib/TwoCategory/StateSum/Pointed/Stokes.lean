/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:02:06 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Fields
public import CatLib.TwoCategory.Pointed.Pentagon.Subgroup
public import CatLib.TwoCategory.Structural.Cover.Pullback

/-! # Stokes' formula, cochain changes and boundary counterterms

The boundary records the two lists of positive and negative ordered
tetrahedra. A closed input requires only pairing with the opposite
orientation, with multiplicities. The local simplex calculation applies
also to boundaries and to a subgroup trivializing a bulk twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {V G H A : Type*} [Group G] [Group H] [CommGroup A]

abbrev Tet (V : Type*) := Fin 4 → V
def tetra (c : Cell V) (i : Fin 5) : Tet V := c.v ∘ i.succAbove

def faces (c : Cell V) (p : Bool) : List (Tet V) :=
  if c.pos = p then [tetra c 0, tetra c 2, tetra c 4] else [tetra c 1, tetra c 3]

def boundary (C : Chain V) (p : Bool) := C.flatMap (fun c => faces c p)

def Closed (C : Chain V) : Prop := (boundary C true).Perm (boundary C false)

def flux (F : Tet V → A) (C : Chain V) : A :=
  ((boundary C true).map F).prod / ((boundary C false).map F).prod

def differential (F : Tet V → A) (c : Cell V) : A :=
  F (tetra c 0) * F (tetra c 2) * F (tetra c 4) / (F (tetra c 1) * F (tetra c 3))

theorem Closed.flux_one {C : Chain V} (h : Closed C) (F : Tet V → A) :
    flux F C = 1 := div_eq_one.mpr ((List.Perm.map F h).prod_eq)

theorem flux_cons (F : Tet V → A) (C : Chain V) (c : Cell V) :
    flux F (c :: C) = orient c.pos (differential F c) * flux F C := by
  unfold flux boundary
  simp only [List.flatMap_cons,List.map_append,List.prod_append]
  rw [mul_div_mul_comm]
  cases h : c.pos <;> simp [faces,h,orient,differential,mul_assoc]

/-- Cancel every internal tetrahedron without ordering the contractions. -/
theorem stokes (F : Tet V → A) (X Y : Cell V → A) (C : Chain V)
    (h : ∀ c ∈ C, X c = Y c * orient c.pos (differential F c)) :
    (C.map X).prod = (C.map Y).prod * flux F C := by
  induction C with
  | nil => simp [flux,boundary]
  | cons c C ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      h c List.mem_cons_self,ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),flux_cons]
    ac_rfl

def holonomy (j : G → G → G → A) (g : FieldData V G) (t : Tet V) : A :=
  j (g (t 0) (t 1)) (g (t 1) (t 2)) (g (t 2) (t 3))

/-- On flat edge labels, the simplicial boundary is the bar differential. -/
theorem differential_holonomy {C : Chain V} {g : FieldData V G} (h : Flat C g)
    (j : G → G → G → A) {c : Cell V} (hc : c ∈ C) :
    differential (holonomy j g) c = fourCoboundary j
      (g (c.v 0) (c.v 1)) (g (c.v 1) (c.v 2))
      (g (c.v 2) (c.v 3)) (g (c.v 3) (c.v 4)) := by
  rw [fourCoboundary, h _ hc 1 2 3, h _ hc 0 1 2, h _ hc 2 3 4]
  rfl

def push (f : G →* H) (g : FieldData V G) : FieldData V H :=
  fun x y => f (g x y)

variable {M : Model G A} {N : Model H A} {f : G →* H}
    {C : Chain V} {g : FieldData V G}

/-- A change of pentagonator is visible only at the boundary. -/
theorem gauge_stokes (F : Gauge M N f) (h : Flat C g) :
    amplitude M C g = amplitude N C (push f g) * flux (holonomy F.iso.scalar g) C := by
  apply stokes
  intro c hc
  unfold weight
  rw [differential_holonomy h _ hc,F.boundary,orient_mul]
  rfl

theorem gauge_closed (F : Gauge M N f) (t : Closed C) (h : Flat C g) :
    amplitude M C g = amplitude N C (push f g) := by
  rw [gauge_stokes F h,t.flux_one,mul_one]

/-- A subgroup trivialization produces exactly the boundary action
for any flat field extending the boundary reduction to the interior. -/
theorem subgroup_stokes {S : Subgroup G} (T : Trivialization M.scalar S)
    {a : FieldData V S} (h : Flat C a) :
    amplitude M C (push S.subtype a) = flux (holonomy T.j a) C := by
  have e : (C.map (fun _ => (1 : A))).prod = 1 := by simp
  rw [← one_mul (flux _ _),← e]
  apply stokes
  intro c hc
  rw [one_mul,differential_holonomy h _ hc]
  unfold weight push
  simp only [Subgroup.coe_subtype,T.boundary]

theorem Z_gauge {k : Type*} [Field k] [Fintype G] [Fintype V] {M N : Model G kˣ}
    (F : Gauge M N (MonoidHom.id G)) (t : Closed C) : Z M C = Z N C := by
  unfold Z
  congr 1
  exact Finset.sum_congr rfl fun a _ => congrArg Units.val (gauge_closed F t a.property.flat)

end CatLib.TwoCategory.StateSum
