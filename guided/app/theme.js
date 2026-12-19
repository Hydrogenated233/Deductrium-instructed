// Apply the saved preference before first paint, including embedded workbenches.
(() => {
    const key = 'deductrium2_theme';
    const system = matchMedia('(prefers-color-scheme: dark)');
    const normalize = value => ['light','dark'].includes(value) ? value : 'auto';
    let preference = 'auto';
    try { preference = normalize(localStorage.getItem(key)); } catch {}
    function apply() {
        const theme = preference === 'auto' ? (system.matches ? 'dark' : 'light') : preference;
        document.documentElement.dataset.theme = theme;
        document.documentElement.style.colorScheme = theme;
        const themeColor = document.querySelector('meta[name="theme-color"]');
        if (themeColor) themeColor.content = getComputedStyle(document.documentElement).getPropertyValue('--paper').trim();
        for (const select of document.querySelectorAll('[data-theme-select]')) select.value = preference;
    }
    document.addEventListener('change', event => {
        if (!event.target.matches('[data-theme-select]')) return;
        preference = normalize(event.target.value);
        try { localStorage.setItem(key, preference); } catch {}
        apply();
    });
    window.addEventListener('storage', event => {
        if (event.key !== key && event.key !== null) return;
        preference = normalize(event.newValue);
        apply();
    });
    system.addEventListener('change', apply);
    document.addEventListener('DOMContentLoaded', apply);
    apply();
})();
