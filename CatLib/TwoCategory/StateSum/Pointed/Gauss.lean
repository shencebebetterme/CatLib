/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:19:27 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Boundary

/-! # Boundary gauge symmetry

Cancel the paired tetrahedra before computing the transgression phase.
The remaining edge labels carry a twisted right action. On extendible
boundary fields the cocycle law follows by gluing two changes of frame.
The finite sum over extensions satisfies the resulting Gauss constraint.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Gauss
open Pointed.Pentagon
open scoped Classical

variable {V G k : Type*} [Group G] [Field k] {C : Chain V}

/-- A signed boundary presentation. The difference of the lists agrees
with that of the two boundary lists. This permits adding the same
tetrahedron on both sides, even one outside the chain. -/
structure Cut (C : Chain V) where
  pos : List (Tet V)
  neg : List (Tet V)
  balance : (boundary C true ++ neg).Perm (boundary C false ++ pos)

/-- Consecutive edge slots of the chosen tetrahedra. -/
def On (d : Cut C) (x y : V) : Prop :=
  ∃ t ∈ d.pos ++ d.neg, ∃ i : Fin 3, t i.castSucc = x ∧ t i.succ = y

abbrev Port (d : Cut C) := {e : V × V // On d e.1 e.2}

variable (d : Cut C)

def fill (a : Port d → G) : FieldData V G :=
  fun x y => if h : On d x y then a ⟨(x,y),h⟩ else 1

def read (g : FieldData V G) := observe (Subtype.val : Port d → V × V) g

theorem fill_read (g : FieldData V G) {x y : V} (h : On d x y) :
    fill d (read d g) x y = g x y := dite_eq_left h

/-- Change the local frames on the boundary. -/
def rotate (s : V → G) (a : Port d → G) := read d (act C s (fill d a))

theorem read_act (s : V → G) (g : FieldData V G) :
    read d (act C s g) = rotate d s (read d g) := by
  funext i
  simp only [rotate,read,observe,act,fill,dite_eq_left i.property]

theorem rotate_mul (s t : V → G) (a : Port d → G) :
    rotate d t (rotate d s a) = rotate d (s*t) a := by
  change rotate d t (read d (act C s (fill d a))) = _
  rw [← read_act,act_mul]
  rfl

@[simp] theorem rotate_one (a : Port d → G) : rotate d 1 a = a := by
  funext i
  simp [rotate,read,observe,fill,i.property]

def frames (s : V → G) : Equiv.Perm (Port d → G) where
  toFun := rotate d s
  invFun := rotate d s⁻¹
  left_inv a := by rw [rotate_mul, mul_inv_cancel, rotate_one]
  right_inv a := by rw [rotate_mul, inv_mul_cancel, rotate_one]

def bulk (C : Chain V) (s : V → G) : Equiv.Perm (Ordinary C G) where
  toFun g := ⟨changeFrame C s g.val,by
    intro x
    change act C s g.val.val x x = _
    simp [act,g.property]⟩
  invFun g := ⟨changeFrame C s⁻¹ g.val,by
    intro x
    change act C s⁻¹ g.val.val x x = _
    simp [act,g.property]⟩
  left_inv g := Subtype.ext (Subtype.ext ((act_mul C s s⁻¹ g.val.val).trans (by simp)))
  right_inv g := Subtype.ext (Subtype.ext ((act_mul C s⁻¹ s g.val.val).trans (by simp)))

variable (M : Model G kˣ)

def charge (s : V → G) (a : Port d → G) : kˣ :=
  let f := phase M s (fill d a) (act C s (fill d a))
  (d.pos.map f).prod / (d.neg.map f).prod

/-- The boundary phase can be calculated without the interior labels. -/
theorem charge_read (s : V → G) (g : FieldData V G) :
    charge d M s (read d g) = flux (phase M s g (act C s g)) C := by
  let F := phase M s g (act C s g)
  have e (l : List (Tet V)) (h : ∀ t ∈ l, t ∈ d.pos ++ d.neg) :
      l.map (phase M s (fill d (read d g)) (act C s (fill d (read d g)))) = l.map F := by
    apply List.map_congr_left
    intro t ht
    have a (i : Fin 3) := fill_read d g (x := t i.castSucc) (y := t i.succ)
      ⟨t,h t ht,i,rfl,rfl⟩
    have a0 : fill d (read d g) (t 0) (t 1) = _ := a 0
    have a1 : fill d (read d g) (t 1) (t 2) = _ := a 1
    have a2 : fill d (read d g) (t 2) (t 3) = _ := a 2
    simp only [F,phase,holonomy,together,act,a0,a1,a2]
    rfl
  have he := (d.balance.map F).prod_eq
  simp only [List.map_append,List.prod_append] at he
  unfold charge flux
  dsimp only
  rw [e _ (fun t h => List.mem_append_left _ h),e _ (fun t h => List.mem_append_right _ h),
    div_eq_div_iff_mul_eq_mul,mul_comm]
  exact he.symm

theorem transform (s : V → G) {g : FieldData V G} (h : Flat C g) :
    amplitude M C (act C s g) = amplitude M C g * charge d M s (read d g) := by
  rw [charge_read,vertex_stokes M s h]

/-- On extendible boundary fields the two successive prisms satisfy
the transgressed cocycle law. -/
theorem charge_mul (s t : V → G) {g : FieldData V G} (h : Flat C g) :
    charge d M (s*t) (read d g) =
      charge d M s (read d g) * charge d M t (rotate d s (read d g)) := by
  apply mul_left_cancel (a := amplitude M C g)
  rw [← transform d M _ h, ← act_mul,transform d M _ (h.act s),transform d M s h,
    read_act,mul_assoc]

variable [Fintype V] [Fintype G]

def state := wave M C (Subtype.val : Port d → V × V)

/-- A twisted Gauss law, also valid when a boundary field has no extensions. -/
theorem covariance (s : V → G) (a : Port d → G) :
    state d M (rotate d s a) = (charge d M s a).val * state d M a := by
  unfold state wave
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (bulk C s).symm
  intro x
  obtain ⟨g,rfl⟩ := (bulk C s).surjective x
  rw [Equiv.symm_apply_apply]
  change (if read d (act C s g.val.val) = rotate d s a then
    (amplitude M C (act C s g.val.val)).val else 0) = _ *
      (if read d g.val.val = a then _ else _)
  simp only [read_act,show rotate d s (read d g.val.val) = rotate d s a ↔ read d g.val.val = a
    from (frames d s).injective.eq_iff,transform d M _ g.val.property.flat]
  split
  · next e => rw [e,Units.val_mul,mul_comm]
  · exact (mul_zero _).symm

/-- A nontrivial stabilizer character forbids that boundary sector. -/
theorem selection (s : V → G) (a : Port d → G) (e : rotate d s a = a)
    (h : charge d M s a ≠ 1) : state d M a = 0 := by
  have w := covariance d M s a
  rw [e] at w
  by_contra n
  exact h (Units.ext (mul_right_cancel₀ n (w.symm.trans (one_mul _).symm)))

/-- Average over changes of frame, transporting each state back
along the transgressed line. -/
def project (f : (Port d → G) → k) (a : Port d → G) : k :=
  (Fintype.card (V → G) : k)⁻¹ *
    ∑ s : V → G, ((charge d M s a)⁻¹).val * f (rotate d s a)

/-- The image satisfies the Gauss constraint on extendible fields. -/
theorem project_covariant (f : (Port d → G) → k) (s : V → G)
    {g : FieldData V G} (h : Flat C g) :
    project d M f (rotate d s (read d g)) =
      (charge d M s (read d g)).val * project d M f (read d g) := by
  unfold project
  rw [mul_left_comm,Finset.mul_sum (a := (charge d M s (read d g)).val)]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft s)
  intro t
  change _ = _ * (((charge d M (s*t) (read d g))⁻¹).val * _)
  rw [rotate_mul,charge_mul d M s t h,mul_inv,Units.val_mul,← mul_assoc,
    ← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  rfl

theorem project_fixed [CharZero k] (f : (Port d → G) → k) (a : Port d → G)
    (e : ∀ s : V → G, f (rotate d s a) = (charge d M s a).val * f a) :
    project d M f a = f a := by
  have ne : (Fintype.card (V → G) : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold project
  simp only [e, ← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel₀ ne,one_mul]

theorem project_state [CharZero k] : project d M (state d M) = state d M :=
  funext fun a => project_fixed d M _ a (fun s => covariance d M s a)

theorem project_twice [CharZero k] (f : (Port d → G) → k)
    {g : FieldData V G} (h : Flat C g) :
    project d M (project d M f) (read d g) = project d M f (read d g) :=
  project_fixed d M _ _ (fun s => project_covariant d M f s h)

/-- A flat extension, with no constraint on labels outside the region.
See `admits_iff_ordinary` for slots supported on actual edges. -/
def Admits (a : Port d → G) : Prop := ∃ g, Flat C g ∧ read d g = a

omit [Fintype V] [Fintype G] in
/-- An ordinary extension exists exactly when a flat extension exists
and every observed slot outside the chain is labelled by the unit. -/
theorem ordinary_iff (a : Port d → G) :
    (∃ g : Ordinary C G, read d g.val.val = a) ↔
      Admits d a ∧ ∀ i : Port d, ¬ Edge C i.val.1 i.val.2 → a i = 1 := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨⟨g.val.val,g.val.property.flat,rfl⟩,fun i h => ?_⟩
    change g.val.val i.val.1 i.val.2 = 1
    by_cases e : i.val.1 = i.val.2
    · rw [e,g.property]
    · exact g.val.property.outside _ _ e h
  · rintro ⟨⟨g,h,rfl⟩,z⟩
    let f : FieldData V G := fun x y => if Edge C x y then g x y else 1
    have l : Legal C f := by
      constructor
      · intro c hc i j k
        simpa only [f,Edge.of_mem hc,↓reduceIte] using h c hc i j k
      · intro x y _ n
        simp [f,n]
    have t (x : V) : f x x = 1 := by
      by_cases e : Edge C x x
      · exact l.flat.loop e
      · simp [f,e]
    refine ⟨⟨⟨f,l⟩,t⟩,funext fun i => ?_⟩
    change f i.val.1 i.val.2 = g i.val.1 i.val.2
    unfold f
    split
    · rfl
    · next n => exact (z i n).symm

omit [Fintype V] [Fintype G] in
/-- On supported observations the flat fields and the ordinary colorings
have the same boundary restrictions. -/
theorem admits_iff_ordinary (s : ∀ i : Port d, Edge C i.val.1 i.val.2) (a : Port d → G) :
    Admits d a ↔ ∃ g : Ordinary C G, read d g.val.val = a := by
  rw [ordinary_iff]
  exact ⟨fun h => ⟨h,fun i e => (e (s i)).elim⟩,And.left⟩

/-- The finite gauge projector, acting by zero on forbidden boundary
labels. Its domain contains all functions on the exposed edges. -/
def projector : ((Port d → G) → k) →ₗ[k] ((Port d → G) → k) where
  toFun f a := if Admits d a then project d M f a else 0
  map_add' f g := by
    funext a
    by_cases e : Admits d a <;> simp [e,project,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext a
    by_cases e : Admits d a
    · simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,ite_eq_left e,project]
      rw [mul_left_comm c,Finset.mul_sum (a := c)]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_left_comm c]
    · simp [e]

theorem projector_eq (f : (Port d → G) → k) {g : FieldData V G} (h : Flat C g) :
    projector d M f (read d g) = project d M f (read d g) :=
  ite_eq_left ⟨g,h,rfl⟩

/-- The weighted gauge average is an idempotent linear operator. -/
theorem idempotent [CharZero k] :
    (projector d M).comp (projector d M) = projector d M := by
  apply LinearMap.ext
  intro f
  funext a
  rw [LinearMap.comp_apply]
  by_cases e : Admits d a
  · obtain ⟨g,h,rfl⟩ := e
    rw [projector_eq d M _ h,projector_eq d M _ h,← project_twice d M f h]
    unfold project
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← read_act,projector_eq d M _ (h.act s)]
    rfl
  · simp [projector,e]

theorem physical [CharZero k] : projector d M (state d M) = state d M := by
  funext a
  by_cases e : Admits d a
  · obtain ⟨g,h,rfl⟩ := e
    rw [projector_eq d M _ h,project_state]
  · change (if Admits d a then _ else (0 : k)) = _
    rw [ite_eq_right e]
    symm
    apply Finset.sum_eq_zero
    intro g _
    exact ite_eq_right (fun p => e ⟨g.val.val,g.val.property.flat,p⟩)

/-- The physical subspace consists precisely of supported, covariant
states. This criterion involves no choice of orbit representatives. -/
theorem mem_range [CharZero k] (f : (Port d → G) → k) :
    f ∈ LinearMap.range (projector d M) ↔
      (∀ a, ¬Admits d a → f a = 0) ∧
      (∀ a, Admits d a → ∀ s, f (rotate d s a) = (charge d M s a).val * f a) := by
  constructor
  · rintro ⟨w,rfl⟩
    constructor
    · intro a e
      exact ite_eq_right e
    · rintro _ ⟨g,h,rfl⟩ s
      rw [← read_act,projector_eq d M _ (h.act s),projector_eq d M _ h,read_act]
      exact project_covariant d M w s h
  · rintro ⟨e,t⟩
    refine ⟨f,funext fun a => ?_⟩
    change (if Admits d a then project d M f a else 0) = f a
    split
    · next h => exact project_fixed d M f a (t a h)
    · next h => exact (e a h).symm

end CatLib.TwoCategory.StateSum.Gauss
