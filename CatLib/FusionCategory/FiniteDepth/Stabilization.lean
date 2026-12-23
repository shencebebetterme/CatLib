/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:28:49 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Summands

/-! # Stabilization of tensor powers at a full projection -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Category MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : Type*} [Category.{0} C] [Preadditive C] {I : Type*}
    {X Y Z : C} {J : I → C}

/-- The identity of Y is a finite sum of maps through objects of J. -/
def Resolves (J : I → C) (Y : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → I) (p : ∀ t, Y ⟶ J (a t)) (q : ∀ t, J (a t) ⟶ Y),
    ∑ t, p t ≫ q t = 𝟙 Y

/-- The additive closure of X contains Y. -/
def Covers (X Y : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → (Y ⟶ X)) (q : ι → (X ⟶ Y)),
    ∑ t, p t ≫ q t = 𝟙 Y

theorem Resolves.fin (h : Resolves J Y) :
    ∃ (m : ℕ) (a : Fin m → I) (p : ∀ t, Y ⟶ J (a t)) (q : ∀ t, J (a t) ⟶ Y),
      ∑ t, p t ≫ q t = 𝟙 Y := by
  obtain ⟨ι,_,a,p,q,e⟩ := h
  let v := (Fintype.equivFin ι).symm
  exact ⟨_,a ∘ v,fun i => p (v i),fun i => q (v i),(v.sum_comp (fun t => p t ≫ q t)).trans e⟩

theorem Covers.of_retract (r : Retract Y X) : Covers X Y :=
  ⟨Unit,inferInstance,fun _ => r.i,fun _ => r.r,by simp [r.retract]⟩

theorem Covers.resolve (h : Covers X Y) (s : Resolves J X) : Resolves J Y := by
  obtain ⟨ι,_,p,q,h⟩ := h
  obtain ⟨κ,_,a,u,v,s⟩ := s
  refine ⟨ι × κ,inferInstance,a ∘ Prod.snd,fun t => p t.1 ≫ u t.2,fun t => v t.2 ≫ q t.1,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [assoc,← Preadditive.comp_sum]
  simp_rw [← assoc (u _) (v _) (q _),← Preadditive.sum_comp,s,id_comp,h]

theorem Covers.trans (h : Covers X Y) (s : Covers Y Z) : Covers X Z := by
  obtain ⟨ι,_,p,q,h⟩ := h
  obtain ⟨κ,f,a,u,v,w⟩ := s.resolve (J:=fun _ : Unit => X)
    ⟨ι,inferInstance,fun _ => (),p,q,h⟩
  exact ⟨κ,f,u,v,w⟩

/-- A projection is full if its two-sided ideal contains the identity. -/
def Full (e : End Y) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → End Y), ∑ i, a i * e * b i = 1

theorem full_iff (r : Retract X Y) : Full (End.of (r.r ≫ r.i)) ↔ Covers X Y := by
  constructor
  · rintro ⟨ι,_,a,b,h⟩
    refine ⟨ι,inferInstance,fun i => (b i).asHom ≫ r.r,fun i => r.i ≫ (a i).asHom,?_⟩
    simpa only [End.sum_asHom,End.mul_asHom,End.one_asHom,assoc] using
      congrArg End.asHom h
  · rintro ⟨ι,_,p,q,h⟩
    refine ⟨ι,inferInstance,fun i => End.of (r.r ≫ q i),fun i => End.of (p i ≫ r.i),?_⟩
    apply End.ext
    simp only [End.sum_asHom,End.mul_asHom,End.one_asHom,assoc,r.retract_assoc,h]

variable [MonoidalCategory C]

/-- Inserting a retract of the tensor unit into the leftmost factor. -/
def stepRetract (r : Retract (𝟙_ C) X) (n : ℕ) :
    Retract (tensorPowerObject X n) (tensorPowerObject X (n+1)) :=
  (Retract.ofIso (λ_ (tensorPowerObject X n)).symm).trans
    ⟨r.i ▷ _, r.r ▷ _,by rw [← comp_whiskerRight,r.retract,id_whiskerRight]⟩

def stepProjection (r : Retract (𝟙_ C) X) (n : ℕ) : End (tensorPowerObject X (n+1)) :=
  End.of ((stepRetract r n).r ≫ (stepRetract r n).i)

omit [Preadditive C] in
theorem powerRetract (r : Retract (𝟙_ C) X) {i n : ℕ} (h : i ≤ n) :
    Nonempty (Retract (tensorPowerObject X i) (tensorPowerObject X n)) := by
  induction h with
  | refl => exact ⟨Retract.refl _⟩
  | step _ ih => exact ⟨(Classical.choice ih).trans (stepRetract r _)⟩

theorem Covers.left [MonoidalPreadditive C] (h : Covers Y Z) (X : C) :
    Covers (X ⊗ Y) (X ⊗ Z) := by
  obtain ⟨ι,_,p,q,e⟩ := h
  refine ⟨ι,inferInstance,fun i => X ◁ p i,fun i => X ◁ q i,?_⟩
  simp only [← whiskerLeft_comp,← whiskerLeft_sum,e,whiskerLeft_id]

theorem covers_all [MonoidalPreadditive C] (r : Retract (𝟙_ C) X) {n : ℕ}
    (h : Full (stepProjection r n)) (m : ℕ) :
    Covers (tensorPowerObject X n) (tensorPowerObject X m) := by
  have a := (full_iff (stepRetract r n)).mp h
  induction m with
  | zero => exact Covers.of_retract (Classical.choice (powerRetract r (Nat.zero_le n)))
  | succ m ih => exact a.trans (ih.left X)

variable {k : Type} [Field k] [Linear k C]

/-- Once all simple labels occur, the projection stays full at every
subsequent stage of the tower. -/
theorem System.eventually_full {I : Type} [Finite I] (S : System k I X) (r : Retract (𝟙_ C) X) :
    ∃ n, ∀ m ≥ n, Full (stepProjection r m) := by
  let := Fintype.ofFinite I
  choose d hd using S.occurs
  refine ⟨Finset.univ.sup d,fun m hm => (full_iff (stepRetract r m)).mpr ?_⟩
  have t (i : I) := (Classical.choice (hd i)).trans (Classical.choice
    (powerRetract r ((Finset.le_sup (f:=d) (Finset.mem_univ i)).trans hm)))
  obtain ⟨n,a,p,q,e⟩ := S.powers (m+1)
  refine ⟨Fin n,inferInstance,fun i => p i ≫ (t (a i)).i,fun i => (t (a i)).r ≫ q i,?_⟩
  simp only [assoc,Retract.retract_assoc,e]

end CatLib.FiniteDepth
