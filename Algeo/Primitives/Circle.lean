import Mathlib.Data.NNReal.Defs
import Algeo.Primitives.Point

open Real

namespace Algeo

  structure Circle where
    mkRaw::
    center: Point
    radius: NNReal

  structure Arc where
    mkRaw::
    center: Point
    radius: NNReal
    startAngle: Radian
    endAngle: Radian

  namespace Arc
    def toCircle(a: Arc): Circle :=
      ⟨a.1,a.2⟩

    noncomputable def mk(center: Point)(radius startAngle endAngle: Real): Arc :=
      if h: radius ≥ 0 then
        ⟨center, ⟨radius, h⟩, startAngle, endAngle⟩
      else
        ⟨center, ⟨-radius, by
          apply neg_nonneg.mpr
          apply le_of_not_ge
          exact h
        ⟩, startAngle + π, endAngle + π⟩

    noncomputable def mkFromThreePoints(p1 p2 p3: Point): Arc :=
      ⟨p1, p1.distance p2, (p2-p1).toRadian, (p3-p1).toRadian⟩

    noncomputable def startPoint(a: Arc): Point :=
      a.startAngle.toDirection.val * (a.radius: ℝ) + a.center

    noncomputable def endPoint(a: Arc): Point :=
      a.endAngle.toDirection.val * (a.radius: ℝ) + a.center

    noncomputable def radian(a: Arc): NNReal :=
      let p := (toIcoMod_periodic two_pi_pos 0).lift (a.startAngle - a.endAngle)
      ⟨p, by
        have hp_mem :
          p ∈ Set.Ico (0 : ℝ) (2 * π) := by
          unfold p
          refine Quotient.inductionOn (a.startAngle - a.endAngle) ?_
          intro x
          change toIcoMod two_pi_pos 0 x ∈ Set.Ico 0 (2 * Real.pi)
          conv =>
            lhs
            rw [show 2 * π = 0 + 2 * π by simp only [zero_add]]
          apply toIcoMod_mem_Ico
        simp only [Set.mem_Ico] at hp_mem
        exact hp_mem.1⟩

    noncomputable def midAngle(a: Arc): Radian :=
      ((a.endAngle.toReal) + a.radian / 2 : ℝ)

    noncomputable def midPoint(a: Arc): Point :=
      a.midAngle.toDirection.val * (a.radius: ℝ) + a.center
  end Arc


end Algeo
