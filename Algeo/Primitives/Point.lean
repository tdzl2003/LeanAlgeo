import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Algeo.Primitives.Basic

namespace Algeo

structure Point where
  x: ℝ
  y: ℝ

namespace Point
  noncomputable def mid(a: Point)(b: Point) : Point :=
    ⟨(a.x+b.x)/2, (a.y+b.y)/2⟩

  noncomputable def add(a: Point)(b: Point): Point :=
    ⟨a.x+b.x, a.y+b.y⟩

  noncomputable def sub(a: Point)(b: Point): Point :=
    ⟨a.x-b.x, a.y-b.y⟩

  noncomputable def neg(a: Point): Point :=
    ⟨-a.x, -a.y⟩

  noncomputable def mul(a: Point)(k: Real): Point :=
    ⟨a.x*k, a.y*k⟩

  noncomputable def sqNorm(a: Point): NNReal :=
    ⟨a.x ^ 2 + a.y ^ 2, by
      apply add_nonneg
      all_goals apply pow_two_nonneg⟩

  noncomputable def hypot(a: Point): NNReal :=
    NNReal.sqrt a.sqNorm



  @[simp]
  instance : Zero Point where
    zero := ⟨0, 0⟩

end Point

@[simp]
noncomputable instance: HAdd Point Point Point where
  hAdd := Point.add

@[simp]
noncomputable instance: HSub Point Point Point where
  hSub := Point.sub

@[simp]
noncomputable instance: Neg Point where
  neg := Point.neg

@[simp]
noncomputable instance: HMul Point Real Point where
  hMul := Point.mul

namespace Point
  @[simp]
  noncomputable def distance(a b: Point): NNReal :=
    (a-b).hypot
  theorem ne_iff_sub_not_eq_zero{a b: Point}:
    a ≠ b ↔ (b-a) ≠ 0 := by
      simp only [HSub.hSub]
      simp only [Point.sub]
      constructor
      . contrapose
        intro h
        rw [Point.mk.injEq] at ⊢ h
        and_intros
        all_goals apply Eq.symm; rw [← sub_eq_zero]; simp only [h]; rfl
      . contrapose
        intro h
        rw [h]
        simp only [sub_self]
        rfl

  open Real

  noncomputable def toRadian (p : Point) : Radian :=
    let ⟨x, y⟩ := p
    if x = 0 then
      if y < 0 then
        (-π/2: ℝ)
      else if y > 0 then
        (π/2: ℝ)
      else 0
    else if x > 0 then
      (arctan (y/x)) + π
    else
      arctan (y/x)
end Point

def NZPoint := {p: Point // p ≠ 0}

noncomputable def Point.ne_sub{a b: Point}(hne: b≠a): NZPoint :=
  ⟨a-b, by exact Point.ne_iff_sub_not_eq_zero.mp hne⟩

noncomputable def Point.ne_sub1{a b: Point}(hne: a≠b): NZPoint :=
  ⟨a-b, by
    apply Point.ne_iff_sub_not_eq_zero.mp
    exact Ne.symm hne⟩

def Direction := {p: Point // p.sqNorm = 1}

namespace NZPoint

  noncomputable def toDirection(p: NZPoint): Direction :=
    let length := p.val.hypot.toReal
    let p := p.val * (1 / length)
    ⟨p, by sorry⟩

  noncomputable def toRadian(p: NZPoint): Radian :=
    p.val.toRadian

end NZPoint

namespace NZPoint


end NZPoint


end Algeo
