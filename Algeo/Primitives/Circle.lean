import Mathlib.Data.NNReal.Defs
import Algeo.Primitives.Point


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

    noncomputable def mkFromThreePoints(p1 p2 p3: Point): Arc :=
      ⟨p1, p1.distance p2, (p2-p1).toRadian, (p3-p1).toRadian⟩

  end Arc


end Algeo
