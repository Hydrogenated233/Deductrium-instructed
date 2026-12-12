export const bookLine = line => line < 782 ? line : line <= 856 ? line + 2000 : line - 74;
export const mapLine = line => line < 782 ? line : line >= 2782 ? line - 2000 : line + 74;
