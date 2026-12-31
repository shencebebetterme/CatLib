/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:56:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.MatrixFrame

/-! # Generator matrices and polynomial evaluation of words
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable [Group.FG G] {B : MRep G D R}

def letters (G : Type) [Group G] [Group.FG G] : Set G :=
  (Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))).choose

instance (G : Type) [Group G] [Group.FG G] : Finite (letters G) :=
  (Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))).choose_spec.2

theorem generates (G : Type) [Group G] [Group.FG G] :
    Submonoid.closure (range (Subtype.val : letters G → G)) = ⊤ := by
  rw [Subtype.range_coe]
  exact (Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))).choose_spec.1

abbrev Indices (G D : Type) [Group G] [Group.FG G] := letters G × D × D

def encode (B : MRep G D R) : Indices G D → R := fun i => B i.1 i.2.1 i.2.2

theorem encode_scalar (f : R →+* S) : encode (scalar f B) = f ∘ encode B := rfl

theorem encode_injective : Injective (encode (G := G) (D := D) (R := R)) := by
  intro X Y e
  apply MonoidHom.ext
  intro g
  have a : g ∈ Submonoid.closure (range (Subtype.val : letters G → G)) := by
    rw [generates]; trivial
  induction a using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact Matrix.ext fun j k => congrFun e (i,j,k)
  | one => rw [map_one,map_one]
  | mul g h _ _ a b => rw [map_mul,map_mul,a,b]

theorem generator_action {Ω : Type} (X : Ω → MRep G D ℂ) :
    Action (encode ∘ X) (linear ∘ X) := by
  apply Action.generated (generates G)
  intro s
  apply Family.linear
  rintro ⟨i,⟨⟩⟩
  apply Family.fun_iff.mpr
  intro j
  refine ⟨.X (s,j,i), fun z => ?_⟩
  rw [atPoint_X]
  change X z s j i = _
  have e := matrices_apply (A := linear (X z)) s.val j i
  rw [matrices_linear,Pi.basisFun_apply] at e
  rw [e]
  change linear (X z) s.val (Pi.single i 1) j = linear (X z) s.val
    (@Pi.single D (fun _ => ℂ) _ (Classical.typeDecidableEq _) i 1) j
  rw [Subsingleton.elim (Classical.typeDecidableEq D) (inferInstance : DecidableEq D)]

theorem polynomial_words (D : Type) [Fintype D] [DecidableEq D] (g : G) :
    ∃ M : Matrix D D (Poly (Indices G D)), ∀ (R : Type) [CommRing R] (B : MRep G D R),
      (atPoint (encode B)).mapMatrix M = B g := by
  have a : g ∈ Submonoid.closure (range (Subtype.val : letters G → G)) := by
    rw [generates]; trivial
  induction a using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨s,rfl⟩ := h
    exact ⟨Matrix.of (fun i j => .X (s,i,j)),fun _ _ B => Matrix.ext fun i j =>
      atPoint_X (encode B) (s,i,j)⟩
  | one => exact ⟨1,fun _ _ _ => by rw [map_one,map_one]⟩
  | mul g h _ _ a b =>
    obtain ⟨M,u⟩ := a
    obtain ⟨N,v⟩ := b
    exact ⟨M*N,fun _ _ _ => by rw [map_mul,u,v,map_mul]⟩

def W (D : Type) [Fintype D] [DecidableEq D] (g : G) : Matrix D D (Poly (Indices G D)) :=
  (polynomial_words D g).choose

theorem read_word (B : MRep G D R) (g : G) :
    (atPoint (encode B)).mapMatrix (W D g) = B g :=
  (polynomial_words D g).choose_spec R B

def discriminant (b : D → G) : Poly (Indices G D) :=
  (Matrix.of (fun i j => (W D (b i * b j)).trace)).det

theorem eval_discriminant (b : D → G) (B : MRep G D R) :
    atPoint (encode B) (discriminant b) = (gram b B).det := by
  unfold discriminant
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact (map_trace (atPoint (encode B)) (W D (b i * b j))).trans
    (congrArg Matrix.trace (read_word B _))

end CatLib.Frobenius.Deformation
