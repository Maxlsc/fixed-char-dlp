/- MIT License. Ported from kzoacn/binary-logarithms. -/
import Solutions.M01.BinaryLogarithms.Bare.BitDLPStatement
import Solutions.M01.BinaryLogarithms.Bare.BitDLPBridge
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.Solve
set_option autoImplicit true

namespace BinarySolver

theorem polynomial_time : PolynomialTime :=
  of_polynomial_time BinaryDLP.polynomial_time

end BinarySolver

#print axioms BinarySolver.polynomial_time
