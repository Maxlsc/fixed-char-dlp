import Solutions.M01.Bridge.SpecAudit
import Solutions.M01.BinaryLogarithms.Bare.BitDLPSolve

namespace FixedDLP.Prove2Me

theorem m01_impl : FixedPrimeDLP.PolynomialTime 2 :=
  FixedPrimeDLP.binary_polynomialTime.mpr BinarySolver.polynomial_time

end FixedDLP.Prove2Me
