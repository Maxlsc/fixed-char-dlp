/- MIT License. Ported from kzoacn/binary-logarithms. -/
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.BitOrder
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.BitRipple
import Solutions.M01.BinaryLogarithms.Formal.BinaryPT.SemanticsEq
set_option autoImplicit true

/-! Stack-machine implementations of binary addition, truncated
subtraction, and the two order tests on arbitrary tree arguments. -/

namespace BinaryPT.StackVM.Implements

theorem add : Implements (.op .add) := ripple_add.implements

theorem sub : Implements (.op .sub) := ripple_sub.implements

theorem le : Implements (.op .le) := le_of_sub_eq sub eq

theorem lt : Implements (.op .lt) := lt_of_le le

end BinaryPT.StackVM.Implements
